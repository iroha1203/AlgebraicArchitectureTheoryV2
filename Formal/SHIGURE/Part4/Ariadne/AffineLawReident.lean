import Formal.SHIGURE.Part4.Ariadne.AffineLawFrame
import Formal.SHIGURE.Part4.Ariadne.RepairArrows
import Formal.SHIGURE.Part4.Ariadne.RepairGroupoid

/-! # Recovering all affine reidentifications in Theorem 11.13

The square is tested on the actual repaired operations, including
forbidden edges. Only the fixed vertices require zero labels.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {D : Layout K} {S : Set D.Candidate} {P Q : Repair (frame L R K c align) D S}

/-- Theorem 11.13. Each component of an actual reidentification
acts by translation by its vertex label in the original space. -/
theorem reident_action (f : Reident P Q) (x : V) :
    arrow (f.app x) = shift k (label L R x (f.vertex x)) :=
  action L R (f.vertex x)

/-- Theorem 11.13. Evaluate the square of Definition 11.4 at every
input, with the target translation applied after the first repair. -/
theorem reident_square (f : Reident P Q) (e : Edge V) (a : A) :
    label L R e.2.1 (f.vertex e.2.1) + (show A ≃ᵃ[k] A from P.op e) a =
      (show A ≃ᵃ[k] A from Q.op e) (label L R e.1 (f.vertex e.1) + a) := by
  have h := f.square e
  rw [reident_action L R K c align f, reident_action L R K c align f] at h
  exact congrArg (fun g : A ≃ᵃ[k] A => g a) h

/-- Theorem 11.13. Reading the vertex labels distinguishes all
parallel arrows, in particular all automorphisms of a repair. -/
theorem reident_ext {f g : Reident P Q}
    (h : ∀ x, label L R x (f.vertex x) = label L R x (g.vertex x)) : f = g := by
  apply Reident.ext
  intro x
  apply arrow_injective
  rw [reident_action L R K c align f, reident_action L R K c align g, h x]

/-- Theorem 11.13. The two concrete tests of Definition 11.4
characterize exactly the vector families giving a unique arrow. -/
theorem existsUnique_reident_iff (P Q : Repair (frame L R K c align) D S) (b : V → A) :
    (∃! f : Reident P Q, ∀ x, label L R x (f.vertex x) = b x) ↔
      (∀ x ∈ D.P.vertices, b x = 0) ∧
      ∀ (e : Edge V) (a : A), b e.2.1 + (show A ≃ᵃ[k] A from P.op e) a =
        (show A ≃ᵃ[k] A from Q.op e) (b e.1 + a) := by
  constructor
  · rintro ⟨f, hf, _⟩
    constructor
    · intro x hx
      have hz : f.vertex x = 0 := by
        change ((selection L R).coordinates x).symm (Additive.ofMul (f.app x)) = 0
        rw [f.fixed x hx]
        rfl
      rw [← hf x, hz, map_zero]
    · intro e a
      rw [← hf e.2.1, ← hf e.1]
      exact reident_square L R K c align f e a
  · rintro ⟨hfix, hsq⟩
    let f : Reident P Q :=
      { app := fun x => translate k (b x)
        fixed := fun x hx => by
          apply arrow_injective
          change shift k (b x) = (1 : A ≃ᵃ[k] A)
          apply AffineEquiv.ext
          intro a
          change b x + a = a
          rw [hfix x hx, zero_add]
        square := fun e => by
          change shift k (b e.2.1) * (show A ≃ᵃ[k] A from P.op e) =
            (show A ≃ᵃ[k] A from Q.op e) * shift k (b e.1)
          exact AffineEquiv.ext (hsq e) }
    have hf : ∀ x, label L R x (f.vertex x) = b x :=
      fun x => vector_translate (k := k) (b x)
    exact ⟨f, hf, fun g hg => reident_ext L R K c align fun x => (hg x).trans (hf x).symm⟩

end SHIGURE.Ariadne.AffineTower
