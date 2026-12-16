import Formal.SHIGURE.Part4.Ariadne.StrongLiftFactor

/-! # Strong lifts as bijections of hom fibers in Setting 11.1

## Implementation notes

The endpoints are images under `F`, so the two hom fibers can use literal
equalities of base arrows. This keeps the precomposition map in Setting 11.1
visible and avoids transporting arrows along object equalities. The equivalence
with mathlib's lifting property lets us keep `Strong` as the sole predicate.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory
universe u v w t
variable {E : Type u} [Category.{v} E] {B : Type w} [Category.{t} B] {X Y Z : E}

/-- Precomposition on the two hom fibers of Setting 11.1 for any edge `l`. -/
def precompLift (F : E ⥤ B) (l : X ⟶ Y) (u : F.obj Y ⟶ F.obj Z) :
    {h : Y ⟶ Z // F.map h = u} → {g : X ⟶ Z // F.map g = F.map l ≫ u} :=
  fun h => ⟨l ≫ h.val, by rw [F.map_comp, h.property]⟩

/-- The underlying arrow of a lift after precomposition in Setting 11.1. -/
theorem precompLift_val (F : E ⥤ B) (l : X ⟶ Y) (u : F.obj Y ⟶ F.obj Z)
    (h : {h : Y ⟶ Z // F.map h = u}) : (precompLift F l u h).val = l ≫ h.val := rfl

/-- Setting 11.1 characterizes a strong opcartesian edge by bijectivity on the
hom fibers for every target and every base arrow into its image. -/
theorem strong_iff (F : E ⥤ B) (l : X ⟶ Y) :
    Strong F l ↔ ∀ (Z : E) (u : F.obj Y ⟶ F.obj Z),
      Function.Bijective (precompLift F l (Z := Z) u) := by
  constructor
  · intro hl Z u
    apply (Function.bijective_iff_existsUnique _).2
    intro g
    obtain ⟨h, ⟨hh, he⟩, huniq⟩ := Strong.factor hl g.val u g.property
    refine ⟨⟨h, hh⟩, Subtype.ext he, ?_⟩
    intro k hk
    exact Subtype.ext (huniq k.val ⟨k.property, congrArg Subtype.val hk⟩)
  · intro hb
    refine { universal_property' := ?_ }
    intro Z u g hg
    have gm := (IsHomLift.eq_of_isHomLift F (F.map l ≫ u) g).symm
    obtain ⟨h, he, huniq⟩ := (hb Z u).existsUnique ⟨g, gm⟩
    have hh : F.IsHomLift u h.val := (congrArg (fun f => F.IsHomLift f h.val) h.property).mp (IsHomLift.map F h.val)
    refine ⟨h.val, ⟨hh, congrArg Subtype.val he⟩, ?_⟩
    rintro k ⟨hk, hk'⟩
    have km := (IsHomLift.eq_of_isHomLift F u k).symm
    exact congrArg Subtype.val (huniq ⟨k, km⟩ (Subtype.ext hk'))

end SHIGURE.Ariadne
