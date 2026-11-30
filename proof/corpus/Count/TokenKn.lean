import TokenKnRefine
import Substrate.Algebra.Neural.ModifiedKneserNey

open Aeneas Aeneas.Std Result apeiron_token

namespace Apeiron.TokenKn

/-- The extracted body's specification function is the canonical histogram transition. The two
definitions are the same match; this closes the only syntactic gap between the two packages. -/
lemma histStep_eq_canonical (n1 n2 n3 old : Nat) :
    histStep n1 n2 n3 old = Sanguine.ModifiedKneserNey.histStep n1 n2 n3 old := rfl

/-- **The extracted `ContextStat::increment` realises the count-function histogram update.** If the
Rust state carries the bucket cardinalities of a count function `c`, and `count` is the old count of
the successor `w`, then one `increment` returns the state whose buckets are the cardinalities of
`Function.update c w (c w + 1)`. The no-overflow hypotheses are the domain of the extracted body;
`increment_spec` returns `none` outside it. -/
theorem increment_refines_histogram
    {V : ℕ} (c : Fin V → ℕ) (w : Fin V)
    (st : token_kn.ContextStat) (count : Std.U32)
    (hcount : count.val = c w)
    (hn1 : st.n1.val = Sanguine.ModifiedKneserNey.n1 c)
    (hn2 : st.n2.val = Sanguine.ModifiedKneserNey.n2 c)
    (hn3 : st.n3.val = Sanguine.ModifiedKneserNey.n3 c)
    (h1 : st.n1.val + 1 ≤ U32.max)
    (h2 : st.n2.val + 1 ≤ U32.max)
    (h3 : st.n3.val + 1 ≤ U32.max)
    (ht : st.total.val + 1 ≤ U32.max) :
    ∃ r : token_kn.ContextStat,
      token_kn.ContextStat.increment st count = ok (some r) ∧
      r.n1.val = Sanguine.ModifiedKneserNey.n1 (Function.update c w (c w + 1)) ∧
      r.n2.val = Sanguine.ModifiedKneserNey.n2 (Function.update c w (c w + 1)) ∧
      r.n3.val = Sanguine.ModifiedKneserNey.n3 (Function.update c w (c w + 1)) ∧
      r.total.val = st.total.val + 1 := by
  obtain ⟨r, hbody, hr1, hr2, hr3, hrtotal⟩ :=
    increment_spec st count h1 h2 h3 ht
  refine ⟨r, hbody, ?_, ?_, ?_, hrtotal⟩
  · rw [hr1, hcount, hn1, hn2, hn3,
      histStep_eq_canonical, Sanguine.ModifiedKneserNey.n1_update]
  · rw [hr2, hcount, hn1, hn2, hn3,
      histStep_eq_canonical, Sanguine.ModifiedKneserNey.n2_update]
  · rw [hr3, hcount, hn1, hn2, hn3,
      histStep_eq_canonical, Sanguine.ModifiedKneserNey.n3_update]

end Apeiron.TokenKn
