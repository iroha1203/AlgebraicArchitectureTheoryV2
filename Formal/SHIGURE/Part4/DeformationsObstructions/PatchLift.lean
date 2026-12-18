import Formal.SHIGURE.Part4.DeformationsObstructions.PatchRecover

/-! # From a simple root to a unique map of Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V U : Type v} {n : ℕ}
  (F : Fin n → MvPolynomial V B) (e : (Fin n ⊕ U) ≃ V)
  {R : Type w} [CommRing R] [Algebra B R]

open SimpleRoot Ideal.Quotient
variable {N : Ideal R} (f : Chart F e →ₐ[B] R ⧸ N)
  (t : U → R) (ht : mk N ∘ t = free e (values F e f))

/-- Every lift over the chosen free coordinates gives a solution of the
specialized system reducing to the original dependent coordinates. -/
theorem root_of_map (g : Chart F e →ₐ[B] R)
    (hg : (mkₐ B N).comp g = f) (he : free e (values F e g) = t) :
    mk N ∘ dependent e (values F e g) = dependent e (values F e f) ∧
    value (system F e t) (dependent e (values F e g)) = 0 := by
  refine ⟨?_,?_⟩
  · rw [← hg]
    rfl
  · funext i
    rw [system_value,← he,assemble_parts]
    exact zero F e g i

include ht in
/-- The solution of the square system determines one and only one
chart point with the chosen free coordinates. -/
theorem lift_of_root (hu : ∀ x : R, IsUnit (mk N x) → IsUnit x)
    (hs : ∃! z, mk N ∘ z = dependent e (values F e f) ∧ value (system F e t) z = 0) :
    ∃! g : Chart F e →ₐ[B] R, (mkₐ B N).comp g = f ∧ free e (values F e g) = t := by
  obtain ⟨z,⟨hz,he⟩,uniq⟩ := hs
  have h (i : Fin n) : aeval (assemble e t z) (F i) = 0 :=
    (system_value F e t z i).symm.trans (congrFun he i)
  have hd := lifted_unit F e f t ht hu z hz
  have eq := values_point F e _ h hd
  refine ⟨point F e _ h hd,⟨?_,?_⟩,?_⟩
  · apply values_injective F e
    rw [values_comp,eq]
    exact recover F e f t ht z hz
  · rw [eq,free_assemble]
  · rintro g ⟨hg,hg'⟩
    have q := uniq _ (root_of_map F e f t g hg hg')
    apply values_injective F e
    rw [eq,← q,← hg',assemble_parts]

end SHIGURE.SmoothPatch
