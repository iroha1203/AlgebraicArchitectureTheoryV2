import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentData
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Types.Basic

/-! # Distinct choices of a marking with the same underlying record -/

noncomputable section
namespace SHIGURE.MarkedDescent.Example
open CategoryTheory ConstrainedChanges Reconstruction
universe u v w t i j k l

/-- Two labels as a record and also its endpoint. -/
def labels : Core (Type) := ⟨Bool⟩

/-- Exchange the two labels. -/
def swap : labels ≅ labels := Core.isoMk (Equiv.toIso (Equiv.swap (α := Bool) true false))

/-- The chosen identification can be nonidentity. -/
def chosen := endpointFiberObj (𝟭 _) labels labels swap

/-- A nonidentity comparison preserves the two different chosen markings. -/
def comparison : chosen ⟶ endpointFiberObj (𝟭 _) labels labels (Iso.refl _) :=
  endpointFiberHom _ _ swap.hom (Category.comp_id _)

/-- Keeping the underlying record fixed by the identity violates the comparison equation. -/
theorem failure : ¬ ∃ f : chosen ⟶ endpointFiberObj (𝟭 _) labels labels (Iso.refl _),
    f.fst = 𝟙 labels := by
  rintro ⟨f, hf⟩
  have h := endpointFiber_hom_condition (𝟭 _) labels f
  rw [hf] at h
  have h' := congrArg (fun g : labels ⟶ labels => g.iso.hom true) h
  change true = false at h'
  contradiction

/-- Even for identity restriction functors a change of the chosen local
endpoint by the swap changes the marking of the canonical record. -/
theorem restrict_swap :
    let I := 𝟭 (Core Type)
    let R := restrict (F := I) (G := I) (R := I) (S := I) (Iso.refl _) swap
    (R.obj (endpointFiberObj I labels labels (Iso.refl _))).iso.hom = swap.hom := by
  dsimp only
  rw [local_mark]
  change 𝟙 labels ≫ 𝟙 labels ≫ swap.hom = _
  simp

end SHIGURE.MarkedDescent.Example
