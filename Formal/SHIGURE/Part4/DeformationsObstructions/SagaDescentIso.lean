import Formal.SHIGURE.Part4.DeformationsObstructions.SagaDescentMap
import Mathlib.CategoryTheory.NatIso

/-! # The generated coefficient isomorphism of Theorem 12.6

## Implementation notes

The first isomorphism theorem supplies each inverse from kernel equality
and surjectivity. Naturality of the descended forward map then determines
naturality of the inverses without a compatible choice of representative words.
-/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace Reading
variable {P : Presentation.{u,v,w} C} {E : Equations.{u,v,w,t,r,s} C}
variable (L : Reading P E)
variable (h : ∀ A, P.rel A ≤ (L.extend A).ker)
variable (k : ∀ A, (L.extend A).ker ≤ P.rel A)
variable (q : ∀ A, Function.Surjective (L.extend A))

/-- Vanishing and the two completeness tests give the component of Φ at a region. -/
def coefficientIsoAt (A : Cᵒᵖ) : P.semantic.obj A ≅ E.coeff.obj A :=
  AddEquiv.toAddCommGrpIso
    (QuotientAddGroup.liftEquiv (P.rel A) (φ := L.extend A) (q A) (le_antisymm (h A) (k A)))

/-- The forward component is the lift already constructed before completeness. -/
theorem coefficientIsoAt_hom (A : Cᵒᵖ) :
    (L.coefficientIsoAt h k q A).hom = (L.descend h).app A := rfl

/-- The generated comparison Φ on the entire diagram of Theorem 12.6. -/
def coefficientIso : P.semantic ≅ E.coeff :=
  NatIso.ofComponents (L.coefficientIsoAt h k q) (fun f => by
    rw [coefficientIsoAt_hom,coefficientIsoAt_hom]
    exact (L.descend h).naturality f)

/-- Use the descended natural transformation to compute the forward map of Φ. -/
theorem coefficientIso_hom : (L.coefficientIso h k q).hom = L.descend h :=
  NatTrans.ext (funext (L.coefficientIsoAt_hom h k q))

/-- Evaluating Φ on a word class gives the original sum of residuals. -/
theorem coefficientIso_hom_project (A : Cᵒᵖ) (g : P.Word A) :
    (L.coefficientIso h k q).hom.app A (P.project A g) = L.extend A g := by
  rw [coefficientIso_hom,descend_project]

end Reading

end SHIGURE.Saga
