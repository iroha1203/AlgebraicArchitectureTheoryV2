import Mathlib.CategoryTheory.SingleObj
import Formal.SHIGURE.Part4.Ariadne.CycleLocalCompose
import Formal.SHIGURE.Part4.Ariadne.CycleLocalGroup

/-! # The local groupoids of Example 11.16

## Implementation notes

Use the same translation coordinates on all hom sets. The inverse functor
selects the reference repair, so its arrows can be restricted directly at
that repair. Choosing an arbitrary preimage by essential surjectivity would
hide this choice. Composition in `SingleObj` reverses the two factors,
which accounts for commutativity in the functor laws.
-/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open CategoryTheory

/-- Example 11.16 API. The translation coordinates on a piece give a
one-object presentation by taking the zero comparison to its reference. -/
private def translationDelooping {C : Type*} [Groupoid C] {V : Type*} [AddCommGroup V]
    (o : C) (coord : ∀ a b : C, (a ⟶ b) ≃ V)
    (hid : ∀ a, coord a a (𝟙 a) = 0)
    (hcomp : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      coord a c (f ≫ g) = coord a b f + coord b c g) :
    C ≌ SingleObj (Multiplicative V) := by
  let read : C ⥤ SingleObj (Multiplicative V) :=
    { obj _ := SingleObj.star _
      map {a b} f := Multiplicative.ofAdd (coord a b f)
      map_id a := congrArg Multiplicative.ofAdd (hid a)
      map_comp {a b c} f g := congrArg Multiplicative.ofAdd
        ((hcomp f g).trans (add_comm _ _)) }
  let lift : SingleObj (Multiplicative V) ⥤ C :=
    { obj _ := o
      map f := (coord o o).symm (Multiplicative.toAdd f)
      map_id _ := (coord o o).symm_apply_eq.mpr (hid o).symm
      map_comp f g := by
        apply (coord o o).symm_apply_eq.mpr
        rw [hcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact add_comm (Multiplicative.toAdd g) (Multiplicative.toAdd f) }
  refine CategoryTheory.Equivalence.mk read lift
    (NatIso.ofComponents (fun a => asIso ((coord a o).symm 0)) ?_)
    (NatIso.ofComponents (fun a => Iso.refl a) ?_)
  · intro a b f
    apply (coord a o).injective
    change coord a o (f ≫ (coord b o).symm 0) =
      coord a o ((coord a o).symm 0 ≫ (coord o o).symm (coord a b f))
    simp only [hcomp, Equiv.apply_symm_apply, add_zero, zero_add]
  · intro a b f
    change (0 : V) + coord o o ((coord o o).symm (Multiplicative.toAdd f)) =
      Multiplicative.toAdd f + 0
    rw [Equiv.apply_symm_apply, zero_add, add_zero]

variable (T : A ≃ₗ[F] A) (S : Set design.Candidate) (i : Bool)

/-- Example 11.16. At every scope the translation at `t` identifies the
repair groupoid of either edge with `BA`. -/
def sideDelooping : Side T S i ≌ SingleObj (Multiplicative A) :=
  translationDelooping (origin T S i) (sideHom T S i) (side_id T S i) (side_comp T S i)

/-- Example 11.16 API. Read the image of any actual comparison on one edge
in the coordinates used for restriction to the overlap. -/
theorem sideDelooping_map {a b : Side T S i} (f : a ⟶ b) :
    (sideDelooping T S i).functor.map f = Multiplicative.ofAdd (sideHom T S i a b f) := rfl

/-- Example 11.16. With both endpoints shared and no edge in the overlap,
the two translations identify its groupoid with `B(A ⊕ A)`. -/
def seamDelooping : Shared T ≌ SingleObj (Multiplicative (A × A)) :=
  translationDelooping (sharedUnique T).default (seamHom T) (seam_id T) (seam_comp T)

/-- Example 11.16 API. Read the image of a shared comparison in endpoint
order `(s, t)`, common to the two edge restrictions. -/
theorem seamDelooping_map {a b : Shared T} (f : a ⟶ b) :
    (seamDelooping T).functor.map f = Multiplicative.ofAdd (seamHom T a b f) := rfl

end SHIGURE.Ariadne.RoundTrip
