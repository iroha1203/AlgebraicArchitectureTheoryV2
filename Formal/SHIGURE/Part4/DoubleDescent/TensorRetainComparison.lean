import Formal.SHIGURE.Part4.DoubleDescent.WholeContextEdges
import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainFields

/-! # Descent retaining all chosen ambient tensors in Definition 10.4

## Implementation notes

Use the same comparison to declaration fields as in Theorem 10.3.
On the coefficient side keep the actual modules specified by the
model, including the ambient copies of each ordered input tensor.
This lets the exchanges of both projections retain their original
meaning on the overlap.
-/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl

universe u v w t a b c d
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} {S : Scheme.{u}}

/-- The declaration restrictions of the tensor coefficient models in Setting 10.1. -/
def retainedContext (S : Scheme.{u}) (P : PrimitivePresentation.{u}) :
    WholeContext.Presentation (rules S P) where
  model V := Cat.of (Whole S V)
  cut h := keep h S
  read V := fields S V
  equiv V := fields_isEquivalence S V
  square h := eqToIso (keep_fields S h)

/-- The declaration step of Theorem 10.6 for tensor primitives with domains. -/
theorem retained_equiv (S : Scheme.{u}) (K : DeclarationCover U) :
    ((retainedContext S P).compare K).IsEquivalence :=
  (retainedContext S P).compare_equiv K (TensorDecl.transport S P)

variable (K : DeclarationCover U)

/-- The comparison retains every original linear map on every chart containing its sort. -/
theorem retained_map {A B : Whole S U} (f : A ⟶ B) (i : K.Index) (s : SortName (K.piece i)) :
    ((((retainedContext S P).compare K).map f).hom.app i).hom.hom.onSort (Sum.inl s) =
      f.hom.hom.onSort (Sum.inl (SheafBridge.includeSort (K.subset i) s)) :=
  rfl

/-- A transition read as equality in the field presentation fixes each original carrier. -/
private theorem fixed_sort {V : DeclarationContext P} {A B : Whole S V} (f : A ⟶ B)
    (s : SortName V) (e : ∃ p, (fields S V).map f = eqToHom p) :
    HEq (f.hom.hom.onSort (Sum.inl s)) (𝟙 (A.obj.obj.carrier (Sum.inl s))) := by
  let π : LocalData S V ⥤ S.Modules :=
    atSort (R := rules S P) s.val s.property ⋙
      ObjectProperty.ι (show ObjectProperty S.Modules from IsQuasiCoherentModule)
  obtain ⟨p, h⟩ := e
  exact WholeContext.Presentation.fixedMap π p _ h

/-- On each shared original sort the overlap of a global tensor model is the identity. -/
theorem retained_edge (A : Whole S U) (i j : K.Index)
    (s : SortName (WholeContext.Presentation.intersection K (i, j))) :
    let D := retainedContext S P
    let Z := ((D.compare K).obj A).obj
    HEq ((Z.iso.hom (i, j)).hom.hom.onSort (Sum.inl s))
      (𝟙 (((D.source K).obj Z.obj (i,j)).obj.obj.carrier (Sum.inl s))) := by
  have eq := (retainedContext S P).compare_edge_eqToHom K A i j
    (fun {V W} g => keep_fields S g) (fun {V W} _ => rfl)
  let D := retainedContext S P
  let Z := ((D.compare K).obj A).obj
  let u := (D.source K).obj Z.obj (i,j)
  let v := (D.target K).obj Z.obj (i,j)
  have test := fixed_sort (V := WholeContext.Presentation.intersection K (i,j))
    (A := u) (B := v) (Z.iso.hom (i,j)) s eq
  exact test

end SHIGURE.TensorBridge
