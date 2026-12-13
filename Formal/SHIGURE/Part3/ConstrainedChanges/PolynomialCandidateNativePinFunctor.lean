import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitivePolynomialDiagramMode
import Formal.SHIGURE.Part1.TheorySortMaps

/-! # Actual sort-labelled module pins and their native composition -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges RealizationFamilies Opposite
open LocallyFreePolynomialModels

variable {X : Scheme.{u}}

/-- Interpretation pullback has the original target carrier at the original
translated sort, also for an arbitrary quotient theory arrow. -/
theorem pullback_carrier {T U : PolynomialTheory.{u}} (f : T ⟶ U)
    (B : LocallyFreePolynomialModels X U.obj) (s : T.obj.signature.SortType) :
    ((PolynomialTheory.modelPullback f).obj B).str.carrier s =
      B.str.carrier (Theory.sortMap f.hom s) := by
  exact Quotient.inductionOn
    (motive := fun q : T.obj ⟶ U.obj =>
      ((PolynomialTheory.modelPullback (ObjectProperty.homMk q : T ⟶ U)).obj B).str.carrier s =
        B.str.carrier (Theory.sortMap q s))
    f.hom (fun _ => rfl)

variable (M : X.Modules)

/-- Actual module pins retain the original sort as well as every column. -/
abbrev Points (A : TotalCategory (sheafPolynomialDiagramSemantics X)) :=
  Σ s : A.base.obj.signature.SortType, M ⟶ A.fiber.str.carrier s

/-- A native arrow sends a pin through the actual underlying module map
and retains the translated target sort. -/
def map {A B : TotalCategory (sheafPolynomialDiagramSemantics X)} (f : A ⟶ B) :
    Points M A → Points M B
  | ⟨s, p⟩ => ⟨Theory.sortMap f.base.hom s,
    (p ≫ f.fiber.onSort s) ≫ eqToHom (pullback_carrier f.base B.fiber s)⟩

/-- A literal representative acts by its original sheaf map on all columns. -/
theorem map_representative {T U : PolynomialTheory.{u}}
    (A : LocallyFreePolynomialModels X T.obj) (B : LocallyFreePolynomialModels X U.obj)
    (i : Interpretation T.obj U.obj) (f : A ⟶ (interpretationPullbackFunctor i).obj B)
    (s : T.obj.signature.SortType) (p : M ⟶ A.str.carrier s) :
    map M (A := ⟨T, A⟩) (B := ⟨U, B⟩)
      ⟨ObjectProperty.homMk (Theory.ofInterpretation i), f⟩ ⟨s, p⟩ =
      ⟨i.onSort s, p ≫ f.onSort s⟩ := by
  simp only [map, eqToHom_refl, Category.comp_id] <;> rfl

/-- Expose the model pullback unit so the pin action of Definition 8.5 reduces to identity on each
labelled map. -/
private theorem state_id (A : TotalCategory (sheafPolynomialDiagramSemantics X)) :
    (𝟙 A : A ⟶ A).fiber =
      eqToHom ((congrArg (fun G : LocallyFreePolynomialModels X A.base.obj ⥤
        LocallyFreePolynomialModels X A.base.obj => G.obj A.fiber)
        (PolynomialTheory.modelPullback_id (X := X) A.base)).symm) := by
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
  simp only [Functor.toPseudoFunctor'_mapId, eqToIso.inv, Cat.eqToHom_app]

/-- Use model pullback coherence to compute the composite fiber for the pin action of Definition
8.5. -/
private theorem state_comp {A B C : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).fiber = f.fiber ≫ (PolynomialTheory.modelPullback f.base).map g.fiber ≫
      eqToHom ((congrArg (fun G : LocallyFreePolynomialModels X C.base.obj ⥤
        LocallyFreePolynomialModels X A.base.obj => G.obj C.fiber)
        (PolynomialTheory.modelPullback_comp (X := X) f.base g.base)).symm) := by
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
  simp only [Functor.toPseudoFunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app]
  rfl

/-- Project composition over a single theory to module maps for the pin functor of Definition 8.5.
-/
private theorem row_comp_onSort (T : PolynomialTheory.{u})
    {A B C : (sheafPolynomialDiagramSemantics X).obj ⟨op T⟩}
    (f : A ⟶ B) (g : B ⟶ C) (s : T.obj.signature.SortType) :
    (@CategoryStruct.comp ((sheafPolynomialDiagramSemantics X).obj ⟨op T⟩)
      ((sheafPolynomialDiagramSemantics X).obj ⟨op T⟩).str.toCategoryStruct A B C f g).onSort s =
        f.onSort s ≫ g.onSort s := rfl

/-- Reduce model equality to carrier transport at one sort for the pin functor of Definition 8.5. -/
private theorem row_eqToHom_onSort (T : PolynomialTheory.{u})
    {A B : (sheafPolynomialDiagramSemantics X).obj ⟨op T⟩} (same : A = B)
    (s : T.obj.signature.SortType) :
    (@eqToHom ((sheafPolynomialDiagramSemantics X).obj ⟨op T⟩)
      ((sheafPolynomialDiagramSemantics X).obj ⟨op T⟩).str.toCategoryStruct A B same).onSort s =
      eqToHom (congrArg (fun C => C.str.carrier s) same) := by
  cases same
  rfl

/-- Identity preserves the original labelled module map. -/
theorem map_id (A : TotalCategory (sheafPolynomialDiagramSemantics X)) :
    map M (𝟙 A) = id := by
  funext ⟨s, p⟩
  change (⟨s, _⟩ : Points M A) = ⟨s, p⟩
  apply congrArg (fun h : M ⟶ A.fiber.str.carrier s => (⟨s, h⟩ : Points M A))
  rw [state_id]
  simp only [LocallyFreePolynomialModels.eqToHom_onSort, eqToHom_refl, Category.comp_id]

/-- The original native composition acts on the whole module pin by the
two original state maps in order, including the translated sort label. -/
theorem map_comp {A B C : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (f : A ⟶ B) (g : B ⟶ C) :
    map M (f ≫ g) = map M g ∘ map M f := by
  rcases A with ⟨T, A⟩
  rcases B with ⟨U, B⟩
  rcases C with ⟨V, C⟩
  rcases f with ⟨⟨a⟩, f⟩
  rcases g with ⟨⟨b⟩, g⟩
  revert f g
  refine Quotient.inductionOn₂ a b ?_
  intro i j f g
  funext ⟨s, p⟩
  simp only [Function.comp_apply, map]
  rw [state_comp]
  refine Sigma.ext ?_ ?_
  · exact congrFun (Theory.sortMap_comp (Theory.ofInterpretation i) (Theory.ofInterpretation j)) s
  · apply heq_of_eq
    have middle : ((PolynomialTheory.modelPullback (X := X) (ObjectProperty.homMk
        (Theory.ofInterpretation i) : T ⟶ U)).map g).onSort s = g.onSort (i.onSort s) := rfl
    simp only [row_comp_onSort T, row_eqToHom_onSort T, middle, eqToHom_refl, Category.comp_id,
      Category.assoc] <;> rfl

/-- The whole native module pins can be tested against an arbitrary
module source. This functor yields the identity, composition, and inverse
laws for simultaneous original marking equations. -/
def functor : TotalCategory (sheafPolynomialDiagramSemantics X) ⥤ Type u where
  obj := Points M
  map := map M
  map_id := map_id M
  map_comp := map_comp M

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
