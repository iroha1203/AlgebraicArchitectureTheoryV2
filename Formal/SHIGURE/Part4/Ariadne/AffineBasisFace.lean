import Formal.SHIGURE.Part4.Ariadne.AffineBasisPath
import Formal.SHIGURE.Part4.Ariadne.AffineLawDefect
import Formal.SHIGURE.Part4.Ariadne.AffineLawFixed

/-! # Computing face data from primitive tables in Theorem 11.13

## Implementation notes

The two walks at zero give the translation terms of (11.11).
Keeping their signed difference in the vector space lets us compute
it before constructing a frame, which requires linear alignment.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)

/-- Theorem 11.13. The face hypothesis for `frame` can be checked
by comparing the two functions obtained by table lookup. -/
theorem align_iff_carry_eq :
    (∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear) ↔
      ∀ f, carry (table ∘ R) (K.left f) = carry (table ∘ R) (K.right f) := by
  apply forall_congr'
  intro f
  constructor
  · intro h
    funext a
    rw [carry_table, carry_table, h]
  · intro h
    apply LinearEquiv.ext
    intro a
    rw [← carry_table, ← carry_table, h]

/-- Compute (11.11) from the specified translation and the two
path tables, including the sign of the right path. -/
def faceDefect (f : K.F) : A :=
  c f + walk T (K.left f) 0 - walk T (K.right f) 0

/-- Theorem 11.13. Once the face hypothesis holds, the computed
vector gives the actual defect in the kernel at the target. -/
theorem faceDefect_table (f : K.F) :
    faceDefect (table ∘ R) K c f =
      label L R (K.tgt f) ((frame L R K c align).delta f) := by
  rw [faceDefect, walk_table, walk_table]
  exact (delta L R K c align f).symm

/-- Theorem 11.13. On the chosen closed subpresentation, vanishing
of the computed vectors detects every required reference law. -/
theorem fixed_iff_faceDefect_eq_zero (P : Closed K) :
    P.Fixed (frame L R K c align) ↔
      ∀ f ∈ P.faces, faceDefect (table ∘ R) K c f = 0 := by
  rw [fixed_iff]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro _
  rw [faceDefect, walk_table, walk_table]
  exact sub_eq_zero.symm

end SHIGURE.Ariadne.AffineTower
