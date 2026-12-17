import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorData

/-! # Transport without a chosen subdivision in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

/-- Under the additive notation, edge transport is precisely
transport in the vertical subgroup for the first projection. -/
theorem edge_vertical (R : Selection p q X) (e : Edge V) (a : R.A e.1) :
    R.vertical (R.edgeRho e a) =
      Strong.transport (Strong.first (R.base_strong e) (R.base_projected e)) (R.vertical a) := by
  apply Strong.cancel_vertical (Strong.first (R.base_strong e) (R.base_projected e))
  rw [Strong.transport_spec]
  exact R.edge_spec e a

/-- Bijectivity in the kernel coordinates can be used directly at
the level of the strong factors, and conversely. -/
theorem edge_bijective_iff (R : Selection p q X) (e : Edge V) :
    Function.Bijective (R.edgeRho e) ↔
      Function.Bijective (Strong.transport (Strong.first (R.base_strong e) (R.base_projected e))) := by
  have h : (fun a : Vertical p (X e.1) => R.vertical (R.edgeRho e (Additive.ofMul a))) =
      Strong.transport (Strong.first (R.base_strong e) (R.base_projected e)) :=
    funext fun a => edge_vertical R e (Additive.ofMul a)
  rw [← h]
  rfl

/-- Transport along the identity does not change the vertical label. -/
theorem id_transport (p : E ⥤ B) (Y : E) (h : Strong p (𝟙 Y)) :
    Function.Bijective (Strong.transport h) := by
  have hi : ⇑(Strong.transport h) = id := by
    funext a
    apply Strong.cancel_vertical h
    rw [Strong.transport_spec]
    simp
  rw [hi]
  exact Function.bijective_id

namespace Factor
variable (F : Factor R e)

/-- The old transport is the composite in the order of (11.1),
as an equality of actual automorphisms of the target. -/
theorem composite (a : R.A e.1) :
    R.vertical (R.edgeRho e a) =
      Strong.transport (Strong.first F.strongRight F.lowerRight)
        (Strong.transport (Strong.first F.strongLeft F.lowerLeft) (R.vertical a)) := by
  rw [edge_vertical]
  apply Strong.cancel_vertical (Strong.first (R.base_strong e) (R.base_projected e))
  rw [Strong.transport_spec, ← F.comp, Category.assoc, Strong.transport_spec,
    ← Category.assoc F.left, Strong.transport_spec, Category.assoc]

end Factor

end SHIGURE.Ariadne.Subdivision
