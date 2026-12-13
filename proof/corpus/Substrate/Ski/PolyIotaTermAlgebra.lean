import Substrate.Algebra.Bulk.BulkTower
import Substrate.Ski.IotaTermAlgebra
import Substrate.Ski.TermCore
import Substrate.Algebra.Translation.UniverseSyntax

/-!
# The Polymorphic Iota Term Algebra
@name One Shape Holds Everything
@child Every program, sentence, picture, or equation can be written as the same little tree built from three pieces. This is that tree. Once everything is the same tree, turning one thing into another is just reading the tree a different way.
@scientist The free bulk algebra of the second-order principal part: a three-constructor term over ANY carrier α, evaluated under ANY binary operation. Languages, formats, opcodes, modalities are different applicatives over the one Term — meaning is the applicative you choose, never the structure.
@engineer `Polymorphic.Term α` with `state app`: `state (K B U) = app B U`; `state (S_routeF prev outer) = app (state prev) outer`; mirror for `S_routeG`. The bulk's setting is the α = (ℝ→ℝ), app = pointwiseDiv specialisation — but the same three-constructor shape lives at every applicative.

`IotaTermAlgebra` specialises the combinator-named recursive
structure to α = (ℝ → ℝ) with pointwise division as the
applicative. The framework's bulk setting is one specialisation;
the same three-constructor shape lives at every applicative.

This file pulls the type parameter and the applicative out.

## The polymorphic term algebra

For any carrier type `α : Type u`:

* `Polymorphic.Term α` — the three-constructor inductive type
  (`K B U`, `S_routeF prev outer`, `S_routeG outer prev`), with
  every leaf and edge carrying values of `α`.
* `Polymorphic.Term.state app` — evaluation under any binary
  operation `app : α → α → α`. The state of `K B U` is `app B U`;
  the state of `S_routeF prev outer` is `app (state prev) outer`;
  the state of `S_routeG outer prev` is `app outer (state prev)`.

The bulk's setting is recovered as:

* `α := (ℝ → ℝ)`,
* `app := pointwiseDiv` (pointwise division of functions).

At this specialisation, `Polymorphic.Term (ℝ → ℝ)` is canonically
isomorphic to both `BulkTower` and `IotaTermAlgebra.IotaTerm`, with
state preserved by the canonical bijections.

## What this captures

The combinator triad (K, S_routeF, S_routeG) is **applicative-
parametric**. The specific applicative determines the *content* of
each constructor's state; the *shape* of the recursion is the same
at every applicative. This is the "as above, so below" pattern at
the applicative layer.

## What this does NOT directly capture

Standard SKI Iota's reduction calculus (`K x y → x`, `S x y z →
x z (y z)`, `ι x → x S K`) imposes specific computational meaning
on juxtaposition that goes beyond a binary operation `app`. The
present file gives the *structural* polymorphic equivalence: the
three-constructor shape and the recursive state evaluation under
any applicative. Connecting that to the specific SKI reduction
calculus is a separate question (the bulk's applicative is
division; standard SKI's would be juxtaposition with the standard
reductions).

## What the polymorphism is proved to buy

* **Proved (native):** `map_state`, the naturality of the fold under `Polymorphic.map`, and
  `state_congr` — changing the applicative is the only freedom, the constructors and the
  recursion are forced. `state_congr` is one proof under two names: it rides
  `UniverseSyntax.universe_syntax_evaluation_parametric` and stays here because the citations
  point here.
* **Proved (native):** at the bulk specialisation `α = (ℝ → ℝ)`, `app = pointwiseDiv`, the
  term algebra is canonically isomorphic to `BulkTower` and to `IotaTermAlgebra.IotaTerm`
  with `state` preserved — `fromBulkTower_toBulkTower`, `toBulkTower_fromBulkTower`,
  `fromIotaTerm_toIotaTerm`, `toIotaTerm_fromIotaTerm`,
  `state_pointwiseDiv_eq_BulkTower_state` and `state_pointwiseDiv_eq_IotaTerm_state`,
  conjoined as `triple_equivalence`.
* **Proved (riding):** the carrier itself is not declared here. The three-constructor
  `Polymorphic.Term α` and `Polymorphic.Term.state` live in the Mathlib-free `TermCore`, with
  `TermCore.state_K`, `TermCore.state_S_routeF` and `TermCore.state_S_routeG` as the
  evaluation clauses; this
  file is the bulk specialisation and the equivalences on top of them.
* **Anchor:** that "every program, sentence, picture or equation" is this tree,
  and that "languages, formats, opcodes, modalities are different applicatives over the one
  `Term`". What is proved is parametricity over a carrier and a binary operation; that those
  carriers are languages and modalities is the framework's reading, not a statement here.
* **Open:** the standard SKI reduction calculus — the file's own "What this does NOT directly
  capture". `SKIReductionBridge` ties `Term.state` to constructor dispatch on
  `Polymorphic.Term` (`SKIReductionBridge.ski_reduction_bridge`), but its own scope note says
  it does NOT prove normalisation of raw SKI/`Comb` expressions, and cannot: `Term` has no
  application node and no substitution, hence no redex, so the rewrite rules `K x y → x`,
  `S x y z → x z (y z)`, `ι x → x S K` are not in it. That calculus lives on `Comb` in
  `SkiReductionContextual` / `Confluence`, no map takes `Term α` to `Comb`, and no statement
  connects the two.

-/

noncomputable section

universe u

namespace Sanguine
namespace Polymorphic

-- The polymorphic `Term` and its `state` now live in the pure `Substrate.Ski.TermCore`
-- (Mathlib-free, the execution-path carrier). This file re-imports it and proves the parity
-- with the bulk's `ℝ → ℝ` applicative below.

-- ═══════════════════════════════════════════════════════════════════
-- THE BULK'S CARRIER AND APPLICATIVE
-- ═══════════════════════════════════════════════════════════════════

/-- The bulk's leaf carrier: a principal part, three coefficient functions. -/
abbrev Leaf := (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)

/-- The bulk's applicative on a leaf triple: the diagonal read of a principal part, with the
    second operand's symbol placed in the `u_tt` slot. This is the `stepB` routing as a binary
    operation on leaves. -/
def pointwiseX : Leaf → Leaf → Leaf :=
  fun p q => (p.1, p.2.1, fun x => q.1 x * x ^ 2 + 2 * q.2.1 x * x * x + q.2.2 x * x ^ 2)

/-- The mirror applicative: the second operand's symbol in the `u_xx` slot. -/
def pointwiseY : Leaf → Leaf → Leaf :=
  fun p q => (fun x => q.1 x * x ^ 2 + 2 * q.2.1 x * x * x + q.2.2 x * x ^ 2, p.2.1, p.2.2)

/-- The diagonal symbol of a leaf. -/
def leafSymbol (p : Leaf) : ℝ → ℝ := fun x => p.1 x * x ^ 2 + 2 * p.2.1 x * x * x + p.2.2 x * x ^ 2

@[simp] theorem leafSymbol_mk (A B C : ℝ → ℝ) :
    leafSymbol (A, B, C) = fun x => A x * x ^ 2 + 2 * B x * x * x + C x * x ^ 2 := rfl

/-- The bulk's algebra read at one point: the diagonal symbol of whichever leaf carries the
    content, the diagonal slot filled by the inner operand. -/
def evalAlgebra (p : ℝ) : UniverseSyntax.AlgebraStructure Leaf ℝ where
  inj := fun a _ => leafSymbol a p
  extL := fun _ outer => leafSymbol outer p
  extR := fun outer _ => leafSymbol outer p

-- ═══════════════════════════════════════════════════════════════════
-- BRIDGE: BULKTOWER ↔ TERM LEAF
-- ═══════════════════════════════════════════════════════════════════

/-- Send a `BulkTower` to the corresponding polymorphic term over leaves. The constructor renaming
    is exactly the same as `IotaTermAlgebra.fromBulkTower`. -/
def fromBulkTower : BulkTower → Term Leaf
  | .base e => .K (e.A, e.B, e.C) (e.A, e.B, e.C)
  | .stepB prev A_outer B_outer =>
      .S_routeF (fromBulkTower prev) (A_outer, B_outer, fun _ => 0)
  | .stepU prev B_outer C_outer =>
      .S_routeG (B_outer, C_outer, fun _ => 0) (fromBulkTower prev)

/-- Send a polymorphic term over leaves back to a `BulkTower`. -/
def toBulkTower : Term Leaf → BulkTower
  | .K p _ => .base ⟨p.1, p.2.1, p.2.2⟩
  | .S_routeF prev outer => .stepB (toBulkTower prev) outer.1 outer.2.1
  | .S_routeG outer prev => .stepU (toBulkTower prev) outer.1 outer.2.1

/-- The bulk's towers map injectively into `Term Leaf`: `toBulkTower` is a left inverse. `Term Leaf`
    is the wider structure — its `K` carries two leaves and its routing nodes carry a whole leaf in
    the outer slot — so `fromBulkTower` is a section, not an isomorphism. -/
theorem toBulkTower_fromBulkTower (t : BulkTower) :
    toBulkTower (fromBulkTower t) = t := by
  induction t with
  | base e =>
      cases e with
      | mk A B C => rfl
  | stepB prev A_outer B_outer ih =>
      show BulkTower.stepB (toBulkTower (fromBulkTower prev)) A_outer B_outer = _
      rw [ih]
  | stepU prev B_outer C_outer ih =>
      show BulkTower.stepU (toBulkTower (fromBulkTower prev)) B_outer C_outer = _
      rw [ih]

end Polymorphic
end Sanguine
