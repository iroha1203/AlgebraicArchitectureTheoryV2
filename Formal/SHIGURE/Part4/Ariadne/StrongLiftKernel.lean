import Formal.SHIGURE.Part4.Ariadne.StrongLiftData

/-! # The projection kernel of a tower in Setting 11.1

## Implementation notes

Restrict `p.mapAut` to the two vertical subgroups. Working directly with
`Vertical p X` in (11.1) avoids nested subtype projections on every arrow.
`verticalEquivKer` identifies this group with the kernel in Setting 11.1
by keeping the actual automorphism in both directions. Only functoriality
is needed here, before imposing commutativity or choosing lifts.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory
universe u v w t i j
variable {E : Type u} [Category.{v} E] {B : Type w} [Category.{t} B]
  {D : Type i} [Category.{j} D] (p : E ⥤ B) (q : B ⥤ D) (X : E)

/-- The projection of fiber automorphisms in Setting 11.1 uses the image
under `p`, which lies over the identity by verticality for the composite. -/
def projection : Vertical (p ⋙ q) X →* Vertical q (p.obj X) :=
  ((p.mapAut X).comp (Vertical (p ⋙ q) X).subtype).codRestrict
    (Vertical q (p.obj X)) fun a => a.property

/-- For the core comparison in Setting 11.1, reduce a projected arrow to its image. -/
@[simp] theorem projection_arrow (a : Vertical (p ⋙ q) X) :
    arrow (projection p q X a) = p.map (arrow a) := rfl

/-- The subgroup relation behind the inclusion in (11.1) follows from `q`
preserving the identity. -/
theorem vertical_le_comp : Vertical p X ≤ Vertical (p ⋙ q) X := by
  intro a ha
  change q.mapAut (p.obj X) (p.mapAut X a) = 1
  rw [show p.mapAut X a = 1 from ha, map_one]

/-- The inclusion `ι` of Setting 11.1 on the single-subgroup presentation of the kernel. -/
def inclusion : Vertical p X →* Vertical (p ⋙ q) X :=
  Subgroup.inclusion (vertical_le_comp p q X)

/-- In (11.1), reduce an included arrow to the original arrow of the kernel element. -/
@[simp] theorem inclusion_arrow (a : Vertical p X) :
    arrow (inclusion p q X a) = arrow a := rfl

/-- Equality of the actual corrections in (11.1) recovers equality in the subgroup. -/
theorem inclusion_injective : Function.Injective (inclusion p q X) :=
  Subgroup.inclusion_injective (vertical_le_comp p q X)

/-- A correction in (11.1) projects to the identity by its defining equation. -/
@[simp] theorem projection_inclusion (a : Vertical p X) :
    projection p q X (inclusion p q X a) = 1 :=
  Subtype.ext a.property

/-- The kernel condition in Setting 11.1 is precisely verticality for `p`
on the underlying automorphism. -/
theorem mem_ker_projection_iff (a : Vertical (p ⋙ q) X) :
    a ∈ (projection p q X).ker ↔ a.val ∈ Vertical p X :=
  Subtype.ext_iff

/-- The group acting in (11.1) is the full projection kernel of Setting 11.1. -/
def verticalEquivKer : Vertical p X ≃* (projection p q X).ker where
  toFun a := ⟨inclusion p q X a, MonoidHom.mem_ker.mpr (projection_inclusion p q X a)⟩
  invFun b := ⟨b.val.val, (mem_ker_projection_iff p q X b.val).mp b.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' a b := Subtype.ext (map_mul (inclusion p q X) a b)

/-- Under the kernel identification, the subgroup embedding is exactly `ι` in (11.1). -/
theorem verticalEquivKer_apply_val (a : Vertical p X) :
    (verticalEquivKer p q X a).val = inclusion p q X a := rfl

end SHIGURE.Ariadne
