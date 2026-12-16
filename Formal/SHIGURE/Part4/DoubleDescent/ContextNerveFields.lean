import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveComparison
import Formal.SHIGURE.Part4.DoubleDescent.InclusionIntersections
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueEffective

/-! # The context comparison with primitive fields in Theorem 10.6

## Implementation notes

On these presheaves restriction is literal on every retained field.
Only the transition for a family coming from a single global object
reduces to the identity. General transitions still carry the full
sortwise isomorphisms used by the descent construction.
-/

noncomputable section
namespace SHIGURE.Inclusion.Nerve
open CategoryTheory DeclFields DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {D : Type v} [Category.{w} D]
  (R : Rules.{u,v,w,t} P D) {U : DeclarationContext P} (K : DeclarationCover U)

/-- The actual restriction of the primitive interpretation, with its overlap equations. -/
abbrev fields := compare (presheaf R) (Native.meets P) (U := K.piece) (X := U) K.subset

/-- Both reducts of a global model on the intersection agree on the nose. -/
theorem fields_edge (A : Model R U) (i j : K.Index) :
    (edge ((fields R K).obj A).obj i j).hom = 𝟙 _ := rfl

/-- The original structure maps on every declaration. -/
theorem fields_map {A B : Model R U} (f : A ⟶ B) (i : K.Index) :
    ((fields R K).map f).hom.app i = (DeclFields.res R (K.subset i)).map f := rfl

/-- Theorem 10.3 supplies effective context descent in the two-restriction presentation. -/
theorem fields_equiv (M : Transport R) : (fields R K).IsEquivalence := by
  letI : (Inclusion.comparison (presheaf R) (U := K.piece) (X := U) K.subset).IsEquivalence :=
    DeclFields.isEquivalence R K M
  exact compare_isEquivalence (presheaf R) (Native.meets P) (U := K.piece) (X := U) K.subset

end SHIGURE.Inclusion.Nerve
