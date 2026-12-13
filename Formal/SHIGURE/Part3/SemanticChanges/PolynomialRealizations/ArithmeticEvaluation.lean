import Formal.SHIGURE.Part2.Realizations.PolynomialTerms
import Formal.SHIGURE.Part1.StructureMaps

/-! # Evaluation of Chapter 6 polynomial terms on arbitrary primitive maps

## Implementation notes

The Part II term is independent of multilinearity. Its tensor evaluator uses tensor
operations, but here even nonlinear primitives must be allowed. Keeping the three
carrier operations separate from the signature lets a state map preserve addition
without forcing it to fix the carrier. Test schemes will supply these operations
on sections, free charts on coordinate tuples.
-/

universe u
namespace SHIGURE.PolynomialRealizations

open RealizationFamilies

/-- The three operations used by Definition 6.1 on a chosen family of carriers. -/
structure CarrierArithmetic (k : Type u) {sig : Signature.{u}} (A : Structure sig) where
  zero : ∀ s, A.carrier s
  add : ∀ s, A.carrier s → A.carrier s → A.carrier s
  scale : ∀ s, k → A.carrier s → A.carrier s

namespace CarrierArithmetic

variable {k : Type u} {sig : Signature.{u}} {A B : Structure sig}
  {Γ : List sig.SortType} {s : sig.SortType}

/-- Equality of the three operations determines the arithmetic used in Definition 6.1. -/
@[ext] theorem ext {M N : CarrierArithmetic k A}
    (hz : M.zero = N.zero) (ha : M.add = N.add) (hc : M.scale = N.scale) : M = N := by
  cases M
  cases N
  cases hz
  cases ha
  cases hc
  rfl

/-- Evaluate the original term on a typed assignment, using its actual primitive values. -/
def value (M : CarrierArithmetic k A) (x : Assignment A.carrier Γ) :
    ∀ {s}, PolynomialTerm k sig Γ s → A.carrier s
  | _, .var i => x i
  | _, .total f a => A.total f ⟨fun {t} i => value M x (a ⟨t, i⟩)⟩
  | _, .quantity q a => A.quantity q ⟨fun {t} i => value M x (a ⟨t, i⟩)⟩
  | _, .zero t => M.zero t
  | _, .add a b => M.add _ (value M x a) (value M x b)
  | _, .smul c a => M.scale _ c (value M x a)

/-- Satisfaction on this test means equality at every original input. -/
def Satisfies (M : CarrierArithmetic k A) (L : PolynomialLaw k sig Γ s) : Prop :=
  ∀ x : Assignment A.carrier Γ, M.value x L.left = M.value x L.right

/-- Test a Definition 6.1 Law by comparing the two functions on the entire input space. -/
theorem satisfies_iff (M : CarrierArithmetic k A) (L : PolynomialLaw k sig Γ s) :
    M.Satisfies L ↔ (fun x => M.value x L.left) = (fun x => M.value x L.right) :=
  ⟨fun h => funext h, fun e => congrFun e⟩

/-- Structural maps preserving the three carrier operations preserve all term values. -/
theorem value_map (M : CarrierArithmetic k A) (N : CarrierArithmetic k B)
    (f : StructureMap A B) (hz : ∀ t, f.onSort t (M.zero t) = N.zero t)
    (ha : ∀ t a b, f.onSort t (M.add t a b) = N.add t (f.onSort t a) (f.onSort t b))
    (hc : ∀ t c a, f.onSort t (M.scale t c a) = N.scale t c (f.onSort t a))
    (x : Assignment A.carrier Γ) (p : PolynomialTerm k sig Γ s) :
    f.onSort s (M.value x p) = N.value (x.map f.onSort) p := by
  induction p with
  | var i => rfl
  | total g a ih =>
    rw [value, value, f.total_comm]
    apply congrArg (B.total g)
    apply Assignment.ext
    intro t i
    exact ih ⟨t, i⟩
  | quantity q a ih =>
    rw [value, value, f.quantity_comm]
    apply congrArg (B.quantity q)
    apply Assignment.ext
    intro t i
    exact ih ⟨t, i⟩
  | zero t => exact hz t
  | add a b ia ib => rw [value, value, ha, ia, ib]
  | smul c a ia => rw [value, value, hc, ia]

end CarrierArithmetic
end SHIGURE.PolynomialRealizations
