import Formal.SHIGURE.Part4.Ariadne.AffineBasisScript
import Formal.SHIGURE.Part4.Ariadne.PastingExample

/-! # Detecting an uncompensated comparison in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open ReferenceExample
universe u v
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable (L R : Edge (Quiver.SingleObj Bool) → (A ≃ᵃ[k] A))

/-- On the finite reflexive face, one rewrite and the empty
script agree exactly when the specified comparison is zero.
The suffix may have arbitrary invertible linear part. -/
theorem one_rewrite (a : A) :
    (frame L R single (fun _ => a) (fun _ => rfl)).Coherent ↔ a = 0 := by
  rw [coherent_iff_replay]
  have h (g : single.G) :
      replay (table ∘ R) single (fun _ => a) (single.upper g) =
        (word R (CellExample.loop true)).linear a := by
    change carry (table ∘ R) (CellExample.loop true) a + 0 = _
    rw [add_zero, carry_table]
  simp only [h]
  exact ⟨fun e => ((word R (CellExample.loop true)).linear.map_eq_zero_iff).mp (e ()),
    fun e _ => ((word R (CellExample.loop true)).linear.map_eq_zero_iff).mpr e⟩

end SHIGURE.Ariadne.AffineTower
