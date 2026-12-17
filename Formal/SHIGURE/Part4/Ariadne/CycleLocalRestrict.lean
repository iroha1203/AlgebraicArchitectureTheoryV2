import Formal.SHIGURE.Part4.Ariadne.CycleLocalCompose
import Formal.SHIGURE.Part4.Ariadne.CycleLocalGroup

/-! # The two restriction homomorphisms of Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory

/-- The intersection sits inside each side. -/
def inclusion (i : Bool) : overlap.Sub (part i) := by
  cases i
  · exact (part false).inter_left (part true)
  · exact (part false).inter_right (part true)

variable (T : A ≃ₗ[F] A) (S : Set design.Candidate) (i : Bool)

/-- Restrict actual local repairs and all their comparisons to the two vertices. -/
def leg : Side T S i ⥤ Shared T :=
  ObjectProperty.ι (permitted T S (part i)) ⋙
    Patch.restrict (diagram T) emptyPart (inclusion i)

/-- The first coordinate records the shift at s, the second the free parameter at t. -/
theorem leg_read {a b : Side T S i} (g : a ⟶ b) :
    seamHom T _ _ ((leg T S i).map g) =
      (sourceShift T S i a b (sideHom T S i a b g), sideHom T S i a b g) :=
  Prod.ext ((target_iff T S i a b _).mp (LocalReident.translate g.hom).target) rfl

/-- The outward restriction is diagonal and the return restriction twists by T. -/
theorem leg_action {a : Side T S i} (g : a ⟶ a) :
    seamHom T _ _ ((leg T S i).map g) =
      (if i then T (sideHom T S i a a g) else sideHom T S i a a g,
        sideHom T S i a a g) := by
  rw [leg_read, sourceShift, sub_self, add_zero, sub_zero]

/-- At empty scope all comparisons on a side are endomorphisms. -/
theorem empty_leg {a b : Side T ∅ i} (g : a ⟶ b) :
    seamHom T _ _ ((leg T ∅ i).map g) =
      (if i then T (sideHom T ∅ i a b g) else sideHom T ∅ i a b g,
        sideHom T ∅ i a b g) := by
  obtain rfl := (empty_side T i a).trans (empty_side T i b).symm
  exact leg_action T ∅ i g

end SHIGURE.Ariadne.RoundTrip
