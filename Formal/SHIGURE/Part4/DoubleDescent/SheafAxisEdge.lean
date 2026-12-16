import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisSlots
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextTests

/-! # The original sheaf components of a declaration transition

## Implementation notes

Use the same marking at every occurrence of a chart, including the
middle term of a triple. The two intermediate markings on the overlap
cancel by naturality for the given transition.
-/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafBridge
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

/-- The square for the inverse change of marking. -/
theorem marking_inv (h : U ≤ V) (A : Whole S V) (s : SortName U) :
    ((inverseRestrictionIso S h).inv.app A).app s.val s.property ≫
      (marking (restrictDeclarations (inclusion h) A) s).hom =
        (marking A (includeSort h s)).hom := by
  let α := (DeclFields.atSort (R := SheafDecl.rules S P) s.val s.property).mapIso
    ((inverseRestrictionIso S h).app A)
  have z : α.hom = (marking (restrictDeclarations (inclusion h) A) s).hom ≫
      (marking A (includeSort h s)).inv := marking_square h A s
  apply (cancel_epi α.hom).mp
  change α.hom ≫ α.inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc, z, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable (K : DeclarationCover U) (A : (presentation S P).Raw K)
  (i j : K.Index) (s : P.signature.SortType)
  (hi : Declaration.sort s ∈ (K.piece i).declarations)
  (hj : Declaration.sort s ∈ (K.piece j).declarations)

/-- The given morphism of relative sheaves at a common sort. -/
def edge : (A.obj j).carrier ⟨s,hj⟩ ⟶ (A.obj i).carrier ⟨s,hi⟩ :=
  (A.iso.hom (i,j)).onSort ⟨s,hi,hj⟩

/-- Conjugating the declaration transition recovers the given map on the original sheaves. -/
theorem component_comm :
    (presentation S P).component K A i j s hi hj ≫ (marking (A.obj i) ⟨s,hi⟩).hom =
      (marking (A.obj j) ⟨s,hj⟩).hom ≫ edge K A i j s hi hj := by
  let h := (Inclusion.Native.meets P).right (K.piece i) (K.piece j)
  let g := (Inclusion.Native.meets P).left (K.piece i) (K.piece j)
  let t : SortName (WholeContext.Presentation.intersection K (i,j)) := ⟨s,hi,hj⟩
  let f := A.iso.hom (i,j)
  change (((inverseRestrictionIso S h).inv.app (A.obj j)).app s t.property ≫
      (((presentation S P).read _).map f).app s t.property ≫
      ((inverseRestrictionIso S g).hom.app (A.obj i)).app s t.property) ≫ _ = _
  change (_ ≫ _ ≫ ((inverseRestrictionIso S g).hom.app (A.obj i)).app t.val t.property) ≫ _ = _
  rw [marking_square g (A.obj i) t]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id, marking_naturality f t, ← Category.assoc,
    marking_inv h (A.obj j) t]
  rfl

end SHIGURE.SheafSupport
