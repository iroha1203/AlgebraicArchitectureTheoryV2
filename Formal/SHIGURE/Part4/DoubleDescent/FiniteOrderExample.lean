import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderComparison
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesUnitExample

/-! # A single remaining diagonal on the shared two labels in Example 10.5 -/

noncomputable section
namespace SHIGURE.Transition.FiniteOrder.Example
open CategoryTheory AlgebraicGeometry Copying MixedSquare.Example Residual
variable (S : Scheme.{0})

/-- Every comparison in the example is an identity on the common overlap. -/
def edge : Edge (𝟭 (ZariskiSheaf S)) (𝟭 _) (𝟭 _) (𝟭 _) :=
  ⟨𝟭 _, ⟨Iso.refl _, Iso.refl _⟩⟩

/-- Diagonal and triple tests on a single label transition. -/
def test : Tests (𝟭 (ZariskiSheaf S)) (𝟭 _) (ZariskiSheaf S) (ZariskiSheaf S) :=
  ⟨𝟭 _, edge S, 𝟭 _, 𝟭 _, 𝟭 _, edge S, edge S, edge S⟩

/-- In this example the unit already determines the entire transition. -/
theorem unit_iff (X : Data (𝟭 (ZariskiSheaf S)) (𝟭 _)) :
    (test S).valid X ↔ X.iso.hom = 𝟙 _ := by
  change (𝟙 _ ≫ X.iso.hom ≫ 𝟙 _ = 𝟙 _ ∧
    (𝟙 _ ≫ X.iso.hom ≫ 𝟙 _) ≫ (𝟙 _ ≫ X.iso.hom ≫ 𝟙 _) = (𝟙 _ ≫ X.iso.hom ≫ 𝟙 _)) ↔ _
  simp only [Category.id_comp, Category.comp_id]
  exact ⟨And.left, fun h => ⟨h, by rw [h, Category.id_comp]⟩⟩

/-- The unit configuration for a family of diagonal directions. -/
def diagram (I : Type) : Diagram I where
  charts := Cat.of (ZariskiSheaf S)
  overlap _ := Cat.of (ZariskiSheaf S)
  src _ := 𝟭 _
  tgt _ := 𝟭 _
  diagonal _ := Cat.of (ZariskiSheaf S)
  triple _ := Cat.of (ZariskiSheaf S)
  equations _ := test S
  common _ _ _ := Cat.of (ZariskiSheaf S)
  face _ _ _ := Grid.UnitExample.unitFace S

/-- Insert an identity without altering the chosen sheaf. -/
def insert : ZariskiSheaf S ⥤ (test S).valid.FullSubcategory where
  obj A := ⟨⟨A, Iso.refl _⟩, (unit_iff S _).mpr rfl⟩
  map f := ObjectProperty.homMk ⟨f, (Category.comp_id f).trans (Category.id_comp f).symm⟩

/-- The inserted transition is the only permitted one. -/
theorem insert_equiv : (insert S).IsEquivalence where
  faithful := ⟨fun {A B} _ _ h =>
    congrArg (fun f : (insert S).obj A ⟶ (insert S).obj B => f.hom.app) h⟩
  full := ⟨fun {_ _} f => ⟨f.hom.app, rfl⟩⟩
  essSurj := ⟨fun A => by
    refine ⟨A.obj.obj, ⟨ObjectProperty.isoMk _ (isoMk (Iso.refl _) ?_)⟩⟩
    change 𝟙 _ ≫ A.obj.iso.hom = 𝟙 _ ≫ 𝟙 _
    rw [(unit_iff S _).mp A.property]⟩

/-- There are no directions after removing the unique one. -/
theorem emptyRest : IsEmpty (Rest ()) := ⟨fun i => i.property (Subsingleton.elim _ _)⟩
attribute [local instance] emptyRest

/-- A single restriction with the given chart comparison. -/
def step (F : ZariskiSheaf S ⥤ (test S).valid.FullSubcategory) :
    Step (diagram S Unit) () (diagram S (Rest ())) where
  F := F
  G j := isEmptyElim j
  L j := isEmptyElim j
  D j := isEmptyElim j
  T j := isEmptyElim j
  H j := isEmptyElim j
  single j := isEmptyElim j
  pair j := isEmptyElim j
  top j := isEmptyElim j
  side j := isEmptyElim j

/-- Identity insertion gives effective single-direction descent. -/
theorem effective : (step S (insert S)).Effective :=
  ⟨insert_equiv S, fun j => isEmptyElim j, fun j => isEmptyElim j,
    fun j => isEmptyElim j, fun j => isEmptyElim j⟩

/-- The induction step works on sheaves, but replacing the comparison
by a constant sheaf loses the distinction between identity and swap. -/
theorem contrast (x : S) :
    ((step S (insert S)).extend (effective S)).IsEquivalence ∧
    ¬ (step S ((Functor.const _).obj ((insert S).obj (two S)))).Effective := by
  refine ⟨Step.extend_equiv _ _, fun h => ?_⟩
  let F : ZariskiSheaf S ⥤ (test S).valid.FullSubcategory :=
    (Functor.const _).obj ((insert S).obj (two S))
  letI : F.IsEquivalence := h.charts
  exact swap_ne S x (F.map_injective (by rfl))

end SHIGURE.Transition.FiniteOrder.Example
