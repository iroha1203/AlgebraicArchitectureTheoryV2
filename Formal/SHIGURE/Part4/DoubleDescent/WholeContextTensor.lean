import Formal.SHIGURE.Part4.DoubleDescent.WholeContextEdges
import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportRestriction

/-! # Declaration descent on the tensor models of Theorem 10.6

## Implementation notes

Use the actual tensor reduct on each chart. Reconstructing a chart
from the primitive fields alone can replace its auxiliary modules.
The field comparison identifies the two restriction paths on each
original sort while allowing different ambient tensor presentations.
Use heterogeneous equality to record identity between the two
indexed carriers without reducing the entire descent comparison.
-/

noncomputable section
namespace SHIGURE.TensorSupport
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl TensorBridge

universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} {S : Scheme.{u}}

/-- The declaration restrictions of the tensor coefficient models in Setting 10.1. -/
def wholeContext (S : Scheme.{u}) (P : PrimitivePresentation.{u}) :
    WholeContext.Presentation (rules S P) where
  model V := Cat.of (Whole S V)
  cut h := restriction S h
  read V := fields S V
  equiv V := fields_isEquivalence S V
  square h := eqToIso (restriction_fields S h)

/-- The declaration step of Theorem 10.6 for tensor primitives with domains. -/
theorem compare_equiv (S : Scheme.{u}) (K : DeclarationCover U) :
    ((wholeContext S P).compare K).IsEquivalence :=
  (wholeContext S P).compare_equiv K (TensorDecl.transport S P)

variable (K : DeclarationCover U)

/-- The comparison retains every original linear map on every chart containing its sort. -/
theorem compare_map {A B : Whole S U} (f : A ⟶ B) (i : K.Index) (s : SortName (K.piece i)) :
    ((((wholeContext S P).compare K).map f).hom.app i).hom.hom.onSort (Sum.inl s) =
      f.hom.hom.onSort (Sum.inl (SheafBridge.includeSort (K.subset i) s)) :=
  restriction_map (K.subset i) f s

/-- A transition read as equality in the field presentation fixes each original carrier. -/
private theorem fixedSort {V : DeclarationContext P} {A B : Whole S V} (f : A ⟶ B)
    (s : SortName V) (e : ∃ p, (fields S V).map f = eqToHom p) :
    HEq (f.hom.hom.onSort (Sum.inl s)) (𝟙 (A.obj.obj.carrier (Sum.inl s))) := by
  let π : LocalData S V ⥤ S.Modules :=
    atSort (R := rules S P) s.val s.property ⋙
      ObjectProperty.ι (show ObjectProperty S.Modules from IsQuasiCoherentModule)
  obtain ⟨p, h⟩ := e
  exact WholeContext.Presentation.fixedMap π p _ h

/-- On each shared original sort the overlap of a global tensor model is the identity. -/
theorem compare_edge (A : Whole S U) (i j : K.Index)
    (s : SortName (WholeContext.Presentation.intersection K (i, j))) :
    let D := wholeContext S P
    let Z := ((D.compare K).obj A).obj
    HEq ((Z.iso.hom (i, j)).hom.hom.onSort (Sum.inl s))
      (𝟙 (((D.source K).obj Z.obj (i,j)).obj.obj.carrier (Sum.inl s))) := by
  have eq := (wholeContext S P).compare_edge_eqToHom K A i j
    (fun {V W} g => restriction_fields S g) (fun {V W} _ => rfl)
  let D := wholeContext S P
  let Z := ((D.compare K).obj A).obj
  let u := (D.source K).obj Z.obj (i,j)
  let v := (D.target K).obj Z.obj (i,j)
  have test := fixedSort (V := WholeContext.Presentation.intersection K (i,j))
    (A := u) (B := v) (Z.iso.hom (i,j)) s eq
  exact test

end SHIGURE.TensorSupport
