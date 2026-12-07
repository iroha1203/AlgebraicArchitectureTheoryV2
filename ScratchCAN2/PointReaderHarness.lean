import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalPointModels
universe u
noncomputable section
/-! Private carrier-point readout of the same actual sheaf total arrows.
This part is intended inside the existing global leaf, before RawPairwiseGL.
-/
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations
open scoped CategoryTheory.Pseudofunctor.StrongTrans

private theorem sheaf_pullback_carrier {X : Scheme.{u}} {T U : PolynomialTheory.{u}}
    (f : T ⟶ U) (B : LocallyFreePolynomialModels X U.obj) :
    (((sheafPolynomialDiagramSemantics X).map f.op.toLoc).toFunctor.obj B).str.carrier =
      B.str.carrier ∘ Theory.sortMap f.hom := by
  change ((LocallyFreePolynomialModels.PolynomialTheory.modelPullback f).obj B).str.carrier = _
  exact Quotient.inductionOn
    (motive := fun q : T.obj ⟶ U.obj =>
      ((LocallyFreePolynomialModels.PolynomialTheory.modelPullback (X := X)
        (ObjectProperty.homMk q : T ⟶ U)).obj B).str.carrier =
          B.str.carrier ∘ Theory.sortMap q)
    f.hom (fun _ => rfl)

private abbrev SheafPoints {X Y : Scheme.{u}} (g : Y ⟶ X)
    (A : TotalCategory (sheafPolynomialDiagramSemantics X)) :=
  Σ s : A.base.obj.signature.SortType, ModulePoint (A.fiber.str.carrier s) g

private def sheafPointMap {X Y : Scheme.{u}} (g : Y ⟶ X)
    {A B : TotalCategory (sheafPolynomialDiagramSemantics X)} (f : A ⟶ B) :
    SheafPoints g A → SheafPoints g B
  | ⟨s, x⟩ => ⟨Theory.sortMap f.base.hom s,
      cast (congrArg (fun E : X.Modules => ModulePoint E g)
        (congrFun (sheaf_pullback_carrier f.base B.fiber) s))
        (x ≫ (Scheme.Modules.pullback g).map (f.fiber.onSort s))⟩

private theorem sheafPointMap_representative {X Y : Scheme.{u}} (g : Y ⟶ X)
    {T U : PolynomialTheory.{u}}
    (A : LocallyFreePolynomialModels X T.obj) (B : LocallyFreePolynomialModels X U.obj)
    (i : Interpretation T.obj U.obj) (f : A ⟶ B.interpretationPullback i)
    (s : T.obj.signature.SortType) (x : ModulePoint (A.str.carrier s) g) :
    sheafPointMap g (A := ⟨T, A⟩) (B := ⟨U, B⟩)
      ⟨ObjectProperty.homMk (Theory.ofInterpretation i), f⟩ ⟨s, x⟩ =
      ⟨i.onSort s, x ≫ (Scheme.Modules.pullback g).map (f.onSort s)⟩ := rfl

private theorem sheaf_total_state_id {X : Scheme.{u}}
    (A : TotalCategory (sheafPolynomialDiagramSemantics X)) :
    (𝟙 A : A ⟶ A).fiber =
      eqToHom ((congrArg
        (fun F : LocallyFreePolynomialModels X A.base.obj ⥤ LocallyFreePolynomialModels X A.base.obj =>
          F.obj A.fiber)
        (LocallyFreePolynomialModels.PolynomialTheory.modelPullback_id A.base)).symm) := by
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
  simp only [Functor.toPseudoFunctor'_mapId, eqToIso.inv, Cat.eqToHom_app]

private theorem sheaf_total_state_comp {X : Scheme.{u}}
    {A B C : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (f : A ⟶ B) (h : B ⟶ C) :
    (f ≫ h).fiber = f.fiber ≫
      (LocallyFreePolynomialModels.PolynomialTheory.modelPullback f.base).map h.fiber ≫
        eqToHom ((congrArg
          (fun F : LocallyFreePolynomialModels X C.base.obj ⥤ LocallyFreePolynomialModels X A.base.obj =>
            F.obj C.fiber)
          (LocallyFreePolynomialModels.PolynomialTheory.modelPullback_comp f.base h.base)).symm) := by
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
  simp only [Functor.toPseudoFunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app]
  rfl

private theorem sheaf_row_comp_onSort {X : Scheme.{u}} (T : PolynomialTheory.{u})
    {A B C : (sheafPolynomialDiagramSemantics X).obj ⟨op T⟩}
    (f : A ⟶ B) (h : B ⟶ C) (s : T.obj.signature.SortType) :
    (@CategoryStruct.comp ((sheafPolynomialDiagramSemantics X).obj ⟨op T⟩)
      ((sheafPolynomialDiagramSemantics X).obj ⟨op T⟩).str.toCategoryStruct
      A B C f h).onSort s = f.onSort s ≫ h.onSort s := rfl

private theorem sheaf_row_eqToHom_onSort {X : Scheme.{u}} (T : PolynomialTheory.{u})
    {A B : (sheafPolynomialDiagramSemantics X).obj ⟨op T⟩} (same : A = B)
    (s : T.obj.signature.SortType) :
    (@eqToHom ((sheafPolynomialDiagramSemantics X).obj ⟨op T⟩)
      ((sheafPolynomialDiagramSemantics X).obj ⟨op T⟩).str.toCategoryStruct A B same).onSort s =
      eqToHom (congrArg (fun M : (sheafPolynomialDiagramSemantics X).obj ⟨op T⟩ =>
        M.str.carrier s) same) := by
  cases same
  rfl

private theorem sheafPointMap_id {X Y : Scheme.{u}} (g : Y ⟶ X)
    (A : TotalCategory (sheafPolynomialDiagramSemantics X)) :
    sheafPointMap g (𝟙 A) = id := by
  funext ⟨s, x⟩
  change (⟨s, _⟩ : SheafPoints g A) = ⟨s, x⟩
  apply congrArg (fun x : ModulePoint (A.fiber.str.carrier s) g =>
    (⟨s, x⟩ : SheafPoints g A))
  rw [sheaf_total_state_id, sheaf_row_eqToHom_onSort]
  simp only [eqToHom_refl, Functor.map_id, Category.comp_id, cast_eq]

private theorem sheafPointMap_comp {X Y : Scheme.{u}} (g : Y ⟶ X)
    {A B C : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (f : A ⟶ B) (h : B ⟶ C) :
    sheafPointMap g (f ≫ h) = sheafPointMap g h ∘ sheafPointMap g f := by
  rcases A with ⟨T, A⟩
  rcases B with ⟨U, B⟩
  rcases C with ⟨V, C⟩
  rcases f with ⟨⟨a⟩, f⟩
  rcases h with ⟨⟨b⟩, h⟩
  revert f h
  refine Quotient.inductionOn₂ a b ?_
  intro i j f h
  funext ⟨s, x⟩
  simp only [Function.comp_apply, sheafPointMap]
  rw [sheaf_total_state_comp]
  refine Sigma.ext ?_ ?_
  · exact congrFun (Theory.sortMap_comp (Theory.ofInterpretation i) (Theory.ofInterpretation j)) s
  · apply heq_of_eq
    simp only [sheaf_row_comp_onSort, sheaf_row_eqToHom_onSort,
      Functor.map_comp, eqToHom_refl,
      Category.comp_id, Category.assoc, cast_eq]
    rfl

private def sheafPointFunctor {X Y : Scheme.{u}} (g : Y ⟶ X) :
    TotalCategory (sheafPolynomialDiagramSemantics X) ⥤ Type u where
  obj := SheafPoints g
  map := sheafPointMap g
  map_id := sheafPointMap_id g
  map_comp := sheafPointMap_comp g

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
