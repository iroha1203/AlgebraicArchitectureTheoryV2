import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisBase
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextTests

/-! # Testing the tensor declaration cocycle in Theorem 10.6

## Implementation notes

Read the original carriers of each declaration at both endpoints.
The field functor on each shared sort takes both comparison maps to
identities after identifying their source and target modules.
-/

noncomputable section
namespace SHIGURE.TensorAxis
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl TensorBridge DomainCover
universe u v w t a b c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  (K : DeclarationCover U)

/-- At a retained sort of a tensor model, the target comparison
in Definition 10.4 fixes the original module. -/
private theorem square_hom (h : V ≤ U) (X : Whole S U) (s : SortName V) :
    ((((retainedContext S P).square h).hom.app X).app s.val s.property).hom =
      𝟙 (TensorDomains.carrier X.obj (SheafBridge.includeSort h s)) := by
  let π : LocalData S V ⥤ S.Modules :=
    atSort (R := rules S P) s.val s.property ⋙
      ObjectProperty.ι (show ObjectProperty S.Modules from IsQuasiCoherentModule)
  have e := WholeContext.Presentation.fixedMap π _ _
    (eqToHom_app (keep_fields S h) X)
  exact eq_of_heq e

/-- The inverse comparison at the source of a tensor transition in
Definition 10.4 fixes the same module whenever the sort is retained. -/
private theorem square_inv (h : V ≤ U) (X : Whole S U) (s : SortName V) :
    ((((retainedContext S P).square h).inv.app X).app s.val s.property).hom =
      𝟙 (TensorDomains.carrier X.obj (SheafBridge.includeSort h s)) := by
  let π : LocalData S V ⥤ S.Modules :=
    atSort (R := rules S P) s.val s.property ⋙
      ObjectProperty.ι (show ObjectProperty S.Modules from IsQuasiCoherentModule)
  have e := WholeContext.Presentation.fixedMap π _ _
    (eqToHom_app (keep_fields S h).symm X)
  exact eq_of_heq e

/-- Reading a tensor transition of Definition 10.4 at a sort common to
both charts gives its original linear map, even before the cocycle test. -/
theorem component_hom (A : (retainedContext S P).Raw K) (i j : K.Index)
    (s : P.signature.SortType) (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    ((retainedContext S P).component K A i j s hi hj).hom = edge K A i j s hi hj := by
  let h := (Inclusion.Native.meets P).right (K.piece i) (K.piece j)
  let g := (Inclusion.Native.meets P).left (K.piece i) (K.piece j)
  let t : SortName (WholeContext.Presentation.intersection K (i,j)) := ⟨s,hi,hj⟩
  change ((((retainedContext S P).square h).inv.app (A.obj j)).app t.val t.property).hom ≫
      edge K A i j s hi hj ≫
      ((((retainedContext S P).square g).hom.app (A.obj i)).app t.val t.property).hom = _
  erw [square_inv h (A.obj j) t, square_hom g (A.obj i) t,
    Category.id_comp, Category.comp_id]

/-- For the tensor models with domains of Theorem 10.6 with fixed ranks and
degree bounds, the declaration equations of Definition 10.4 are equivalent
to the unit and cocycle equations on the original modules. -/
theorem valid_iff_edges (A : (retainedContext S P).Raw K) :
    (retainedContext S P).valid K A ↔
      (∀ i s hi, edge K A i i s hi hi = 𝟙 _) ∧
      ∀ i j k s hi hj hk, edge K A j k s hj hk ≫ edge K A i j s hi hj =
        edge K A i k s hi hk := by
  let π := ObjectProperty.ι (show ObjectProperty S.Modules from IsQuasiCoherentModule)
  rw [WholeContext.Presentation.valid_iff]
  apply and_congr
  · refine forall_congr' fun i => forall_congr' fun s => forall_congr' fun hi => ?_
    rw [← π.map_injective_iff, π.map_id]
    simp only [π, ObjectProperty.ι_map, component_hom]
    rfl
  · refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun k =>
      forall_congr' fun s => forall_congr' fun hi => forall_congr' fun hj => forall_congr' fun hk => ?_
    rw [← π.map_injective_iff, π.map_comp]
    simp only [π, ObjectProperty.ι_map, component_hom]

end SHIGURE.TensorAxis
