import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalData

/-! # Comparison invariance of primitive conditions in Definition 10.7

## Implementation notes

Naturality moves the comparison from the source of each path to its
target. Cancelling the components at the two ends keeps the argument
valid for arbitrary witness maps. Only marked edges must be invertible.
-/

noncomputable section
namespace SHIGURE.PrimitiveLocal
open CategoryTheory ConstrainedChanges
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]

/-- The transport clause of Definition 10.7 for `accepts` follows from
comparison invariance of the vertex tests and naturality on all edges. -/
theorem transport (H : Tests J) (P : J → ObjectProperty A)
    (stable : ∀ j {X Y}, (X ≅ Y) → P j X → P j Y)
    {X Y : Record J A} (e : X ≅ Y) (h : accepts H P X) : accepts H P Y := by
  let α : X.of ≅ Y.of := e.hom.iso
  refine ⟨fun j => stable j (α.app j) (h.1 j), ?_, ?_⟩
  · intro x y f g req
    rw [← cancel_epi (α.hom.app x), ← α.hom.naturality f, ← α.hom.naturality g,
      cancel_mono]
    exact h.2.1 f g req
  · intro x y f req
    rw [← isIso_comp_left_iff (α.hom.app x) (Y.of.map f), ← α.hom.naturality f,
      isIso_comp_right_iff]
    exact h.2.2 f req

end SHIGURE.PrimitiveLocal
