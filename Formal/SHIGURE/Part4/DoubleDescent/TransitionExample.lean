import Formal.SHIGURE.Part4.DoubleDescent.TransitionData
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareOverlap

/-! # The obstruction of Example 10.5 as failure to lift an arrow -/

noncomputable section
namespace SHIGURE.Transition.Example
open AlgebraicGeometry CategoryTheory Copying MixedSquare.Example

variable (S : Scheme.{0})

/-- The transition at the common sort, already on the common overlap. -/
def label (e : two S ≅ two S) : Data (𝟭 (ZariskiSheaf S)) (𝟭 _) := ⟨two S, e⟩

/-- An identity on the two labels lifts exactly when the declaration
edges agree, the specialization of (10.1) to identity coefficient edges. -/
theorem lift_iff (e : two S ≅ two S) :
    (∃ f : label S e ⟶ label S (Iso.refl _), f.app = 𝟙 (two S)) ↔ (edges S e).Mixed := by
  rw [mixed_iff]
  constructor
  · rintro ⟨f, h⟩
    have a : f.app ≫ 𝟙 (two S) = e.hom ≫ f.app := f.comm
    rw [h] at a
    simpa using a
  · intro h
    refine ⟨⟨𝟙 (two S), ?_⟩, rfl⟩
    change 𝟙 (two S) ≫ 𝟙 _ = e.hom ≫ 𝟙 _
    rw [h]

/-- The same coefficient edge lifts on the identity chart but fails with the flip. -/
theorem contrast (x : S) :
    (∃ f : label S (Iso.refl _) ⟶ label S (Iso.refl _), f.app = 𝟙 (two S)) ∧
    ¬ ∃ f : label S (swap S) ⟶ label S (Iso.refl _), f.app = 𝟙 (two S) := by
  rw [lift_iff, lift_iff, mixed_iff, mixed_iff]
  exact ⟨rfl, (swap_ne _ x).symm⟩

/-- Noninvertible maps also give morphisms of transitions. -/
def collapse : label S (Iso.refl _) ⟶ label S (Iso.refl _) where
  app := constantCarrierMap S (fun _ : Bool => false)
  comm := by
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]

/-- A nonempty overlap detects that the map loses one of the labels. -/
theorem not_isIso (x : S) : ¬ IsIso (collapse S) := by
  intro h
  let p : label S (Iso.refl _) ⟶ label S (Iso.refl _) :=
    ⟨(swap S).hom, by
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]⟩
  have eq : p ≫ collapse S = 𝟙 _ ≫ collapse S := by
    rw [Category.id_comp]
    apply hom_ext
    rfl
  exact swap_ne S x (congrArg Hom.app ((cancel_mono (collapse S)).mp eq))

end SHIGURE.Transition.Example
