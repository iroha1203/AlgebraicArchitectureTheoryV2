import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderComparison
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderAgreement
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderEnumeration

/-! # Induction on the remaining directions in Theorem 10.6

## Implementation notes

A state records the charts still to be glued. Different histories
may use different states on the same index type. The original
restriction is given on each state, with its chartwise comparisons
for inserting one direction. With no directions the chart category
identifies with the global one. The equivalence for nonempty states
is derived by induction, with no compatibility of chosen inverses
assumed.
-/

noncomputable section
namespace SHIGURE.Transition.FiniteOrder
open CategoryTheory Residual
universe w u v a b k

/-- Single-direction comparisons and the coherent restrictions of global objects. -/
structure System (A : Type a) [Category.{b} A] (State : Type w → Type k) where
  /-- Local data at a state. -/
  diagram : ∀ {I}, State I → Diagram.{w,u,v} I
  /-- The original restriction from the global category. -/
  restrict : ∀ {I} (s : State I), A ⥤ (diagram s).Local
  /-- Eliminate the chosen axis. -/
  remove : ∀ {I}, State I → (i : I) → State (Rest i)
  /-- Restrictions and exchanges along this axis. -/
  step : ∀ {I} (s : State I) (i : I), Step (diagram s) i (diagram (remove s i))
  /-- The single-direction descent hypotheses of Theorem 10.3. -/
  effective : ∀ {I} (s : State I) (i : I), (step s i).Effective
  /-- Standard chart comparisons commute with all overlap identifications. -/
  exchange : ∀ {I} (s : State I) (i : I), (diagram s).Agreement (restrict s)
    (restrict (remove s i) ⋙ (step s i).extend (effective s i))
  /-- With no directions there is just the global chart. -/
  unit : ∀ {I} (s : State I), IsEmpty I → (A ≌ (diagram s).charts)
  /-- The prescribed restriction on that chart is the unit identification. -/
  unitIso : ∀ {I} (s : State I) (h : IsEmpty I),
    restrict s ⋙ (diagram s).chartsOf ≅ (unit s h).functor

namespace System
variable {A : Type a} [Category.{b} A] {State : Type w → Type k}
  (S : System.{w,u,v,a,b,k} A State) {I : Type w} (s : State I)

/-- Equivalence of the original restriction for every exhaustive order. -/
theorem restrict_equiv (o : Sequence I) : (S.restrict s).IsEquivalence := by
  induction o with
  | done h =>
    letI := h
    let X := S.diagram s
    let V := fun i => (X.equations i).valid
    letI := emptyComparison_equiv V X.face
    let e : X.Agreement (S.restrict s)
        ((S.unit s h).functor ⋙ emptyComparison V X.face) :=
      Diagram.emptyAgreement (S.unitIso s h)
    exact Functor.isEquivalence_of_iso e.iso.symm
  | next i tail ih =>
    letI := ih (S.remove s i)
    letI := (S.step s i).extend_equiv (S.effective s i)
    exact Functor.isEquivalence_of_iso (S.exchange s i).iso.symm

/-- For finite directions no enumeration must be fixed in advance. -/
theorem isEquivalence [Finite I] : (S.restrict s).IsEquivalence :=
  S.restrict_equiv s (Sequence.nonempty I).some

end System
end SHIGURE.Transition.FiniteOrder
