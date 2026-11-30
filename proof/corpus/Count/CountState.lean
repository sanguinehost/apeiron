import Mathlib.Tactic

/-!
# The count model's conditioning state is a commutative invariant

The product generator reads a next-token distribution from an exact 4-gram table and a set of
bag-of-tokens caches. This file proves what that architecture can condition on, and what it cannot.

The state is the last `k` tokens (the exact table's context) together with the multiset of every
earlier token (the document and decay caches). A mixture of a suffix expert and a bag expert is a
function of that state, so two prefixes with the same suffix and the same bag receive the same
next-token score for every token. The witnesses `P` and `Q` below are permutations of one another
with the same last three tokens, but they order the two events of the story differently: the
soldier draws before the king dies in `P`, after in `Q`. The model assigns them the same
distribution, and no decoder that reads only its state can be plot-coherent on both.

The positive direction is the specification for the next arm: the ordered event tape `plot`
separates the witness, and no function of the bag-and-suffix state equals it. A state that carries
event order is strictly finer than the current one.

## What is proved

* `score_eq_of_perm` — the mixture's score is invariant when the prefix is permuted and the suffix
  is fixed.
* `witness_state` — the two plotted prefixes induce the same state.
* `no_state_decoder_is_coherent`, `no_state_function_outputs_both` — no state-only decoder is
  plot-coherent on both witnesses.
* `no_state_factors_eventTape` — the event tape does not factor through the state.
* `exactRow_of_singleton` — a singleton exact row is a point mass.

## What this does not cover

* `DocCache`'s Rust body is not extracted: it uses `HashMap`. The order invariance of the extracted
  histogram update is `Apeiron.TokenKn.increment_swap_of_ne` in `Count/TokenKn.lean`; the cache's
  own bag property is by construction (`src/doc_cache.rs` stores counts, not positions).
* `TokenKn::read_exact_view` is not an extraction root, so `exactRow` is the specification of the
  read, not its extracted body.
* The theorems are about the conditioning state, not about the fitted weights, the tokenizer or
  the sampler. Another expert is covered only if it is a function of `(suffix, bag)`; `score` is
  the base-plus-cache case.
-/

noncomputable section

namespace Apeiron.CountState

variable {α : Type*}

/-- The bag of a prefix: its tokens with the order forgotten. -/
def bag (xs : List α) : Multiset α := (xs : Multiset α)

/-- The last `k` tokens of a prefix, the exact table's context. -/
def suffix (k : ℕ) (xs : List α) : List α := xs.drop (xs.length - k)

/-- The conditioning state of the exact-row plus document-cache mixture: suffix and bag. The `k`
index is phantom: the state type does not depend on the context length. -/
abbrev State (α : Type*) (_k : ℕ) := List α × Multiset α

/-- The state a prefix induces. -/
def stateOf (k : ℕ) (xs : List α) : State α k := (suffix k xs, bag xs)

/-- Two prefixes that are permutations and share their last `k` tokens induce the same state. -/
theorem stateOf_eq_of_perm {k : ℕ} {xs ys : List α} (h : xs.Perm ys)
    (hs : suffix k xs = suffix k ys) : stateOf k xs = stateOf k ys := by
  simp only [stateOf, hs, bag, Multiset.coe_eq_coe.mpr h]

/-- A mixture of a suffix expert and a bag expert. The base expert reads the context; the cache
expert reads the document as a multiset. -/
def score (k : ℕ) (base : List α → α → ℝ) (cache : Multiset α → α → ℝ) (w : ℝ)
    (xs : List α) (y : α) : ℝ :=
  w * base (suffix k xs) y + (1 - w) * cache (bag xs) y

/-- **The score is a function of the state.** Two prefixes with the same suffix and bag receive the
same next-token score for every token. -/
theorem score_eq_of_perm {k : ℕ} {xs ys : List α} (h : xs.Perm ys)
    (hs : suffix k xs = suffix k ys) (base cache w y) :
    score k base cache w xs y = score k base cache w ys y := by
  simp only [score, hs, bag, Multiset.coe_eq_coe.mpr h]

/-- The story tokens plus the two possible continuations and a neutral closing context. -/
inductive Token
  | soldier | draws | sword | queen | weeps | king | dies | next | later | stop | avenge | mourn
  deriving DecidableEq, Repr

open Token

/-- Prefix one: the soldier draws before the king dies. -/
def P : List Token := [soldier, draws, sword, king, dies, next, later, stop]

/-- Prefix two: the same tokens, with the king's death before the soldier's draw. -/
def Q : List Token := [king, dies, soldier, draws, sword, next, later, stop]

/-- The event tokens whose order is the plot. -/
def isEvent : Token → Bool
  | draws | dies => true
  | _ => false

/-- The plot: the ordered subsequence of event tokens. A bag forgets exactly this. -/
def plot (xs : List Token) : List Token := xs.filter isEvent

/-- The neutral closing context, shared by both prefixes. -/
theorem suffix_three : suffix 3 P = [next, later, stop] ∧ suffix 3 Q = [next, later, stop] := by
  decide

theorem P_perm_Q : P.Perm Q := by decide

/-- **The witness.** Two differently plotted prefixes have the same conditioning state. -/
theorem witness_state : stateOf 3 P = stateOf 3 Q :=
  stateOf_eq_of_perm P_perm_Q (suffix_three.1.trans suffix_three.2.symm)

theorem plot_P : plot P = [draws, dies] := rfl
theorem plot_Q : plot Q = [dies, draws] := by decide

/-- The two plots differ: one has the draw before the death, the other after. -/
theorem witness_plot : plot P ≠ plot Q := by
  rw [plot_P, plot_Q]
  decide

/-- The continuation a plot-coherent writer would choose: revenge if the sword was drawn first,
mourning if the king's death came first. -/
def coherent (xs : List Token) : Token :=
  if plot xs = [draws, dies] then avenge else mourn

theorem coherent_P : coherent P = avenge := by
  simp [coherent, plot_P]

theorem coherent_Q : coherent Q = mourn := by
  simp [coherent, plot_Q]

/-- A decoder is a point mass at `y`: it puts probability one on `y` and zero elsewhere. -/
def IsPointMass (p : Token → ℝ) (y : Token) : Prop :=
  p y = 1 ∧ ∀ z, z ≠ y → p z = 0

/-- **No state-only greedy decoder is plot-coherent on both witnesses.** The model's distribution on
`P` and on `Q` is the same function, but the coherent continuation differs, so a decoder that is
certain of the coherent token at both is impossible. -/
theorem no_state_decoder_is_coherent
    (d : State Token 3 → Token → ℝ)
    (hP : IsPointMass (fun y => d (stateOf 3 P) y) (coherent P))
    (hQ : IsPointMass (fun y => d (stateOf 3 Q) y) (coherent Q)) : False := by
  have ha : d (stateOf 3 P) avenge = 1 := by
    simpa [coherent_P] using hP.1
  have ha' : d (stateOf 3 Q) avenge = 1 := by
    simpa [witness_state] using ha
  have hzero : d (stateOf 3 Q) avenge = 0 := by
    apply hQ.2
    rw [coherent_Q]
    decide
  rw [hzero] at ha'
  norm_num at ha'

/-- **No state-only deterministic decoder outputs both coherent tokens.** A function of the state
assigns the same output to `P` and to `Q`, while the coherent continuation differs. -/
theorem no_state_function_outputs_both (g : State Token 3 → Token) :
    ¬ (g (stateOf 3 P) = coherent P ∧ g (stateOf 3 Q) = coherent Q) := by
  rintro ⟨hP, hQ⟩
  rw [witness_state] at hP
  rw [hP] at hQ
  rw [coherent_P, coherent_Q] at hQ
  exact absurd hQ (by decide)

/-- The ordered event tape: the plot itself. -/
def eventTape (xs : List Token) : List Token := plot xs

/-- The event tape separates the witness. -/
theorem eventTape_separates : eventTape P ≠ eventTape Q := witness_plot

/-- **The solution specification.** No function of the bag-and-suffix state can equal the event
tape on every prefix: a state that carries event order is strictly finer than the current one. -/
theorem no_state_factors_eventTape :
    ¬ ∃ f : State Token 3 → List Token, ∀ xs : List Token, eventTape xs = f (stateOf 3 xs) := by
  rintro ⟨f, hf⟩
  have h : eventTape P = eventTape Q := by
    rw [hf P, hf Q, witness_state]
  exact witness_plot h

/-- The exact row: `count / total`, the read `TokenKn::read_exact_view` returns for the deepest
observed context. -/
def exactRow (count : α → ℕ) (total : ℕ) (y : α) : ℝ :=
  if total = 0 then 0 else (count y : ℝ) / (total : ℝ)

/-- **A singleton context is a point mass.** If the context was observed with exactly one successor
`s`, the exact row gives `s` probability one and every other token zero: the walk through the
4-gram table is deterministic at that context. -/
theorem exactRow_of_singleton [DecidableEq α] {count : α → ℕ} {total : ℕ} {s : α}
    (htotal : total ≠ 0) (hs : count s = total)
    (hother : ∀ y, y ≠ s → count y = 0) :
    ∀ y, exactRow count total y = if y = s then 1 else 0 := by
  intro y
  by_cases hy : y = s
  · subst hy
    simp [exactRow, htotal, hs]
  · have h0 : count y = 0 := hother y hy
    simp [exactRow, htotal, h0, hy]

end Apeiron.CountState
