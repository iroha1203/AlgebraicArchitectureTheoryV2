import Formal.SHIGURE.Part4.DoubleDescent.DeclGluePatch
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsFull
import Formal.SHIGURE.Part4.DoubleDescent.InclusionIso

/-! # Effective descent from transport of the individual declarations -/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
variable (R : Rules.{u,v,w,t} P C) {U : DeclarationContext P}
variable (K : DeclarationCover U) (D : Inclusion.Data (presheaf R) K.piece)
variable (M : Transport R)

/-- The chart comparisons recover the given transition on every overlap. -/
def effective : (comparison R K).obj (global R K D M) ≅ D := by
  refine Inclusion.Data.isoMk (fun i => patch R K D M i) ?_
  intro i j V hi hj
  change 𝟙 _ ≫ (res R hi).map (patch R K D M i).hom =
    (res R hj).map (patch R K D M j).hom ≫ (D.iso i j hi hj).hom
  rw [Category.id_comp]
  apply hom_ext
  intro s h
  have w := identify_comp R K D i j s (hi h) (hj h)
  rw [transition_eq R K D s hi hj h] at w
  exact w.symm

/-- Restricting a global interpretation is an equivalence, including all
noninvertible arrows of the primitive category. -/
theorem isEquivalence (M : Transport R) : (comparison R K).IsEquivalence where
  essSurj := ⟨fun F => ⟨global R K F M, ⟨effective R K F M⟩⟩⟩

/-- The comparison reads the very carrier isomorphisms used to conjugate primitives. -/
theorem effective_app (i : K.Index) (s : P.signature.SortType)
    (h : Declaration.sort s ∈ (K.piece i).declarations) :
    (atSort (R := R) s h).map ((effective R K D M).hom.app i) = (identify R K D i s h).hom :=
  rfl

end SHIGURE.DeclFields
