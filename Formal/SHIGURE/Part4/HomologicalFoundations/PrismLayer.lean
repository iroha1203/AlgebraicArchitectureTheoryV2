import Formal.SHIGURE.Part4.HomologicalFoundations.PrismFixed
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismMove
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismThrough

/-!
# Retraction through one polynomial layer (C.1)

First move the labels, then use the pointed coefficient homotopy on the
fixed variables between the two maps that change labels. In this order the
only operation that can merge terms is a ring homomorphism.
-/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open PolynomialResolution CategoryTheory
universe u

variable {k : Type u} [CommRing k] (B : CommAlgCat.{u} k)
  {X : ℕ → Type u} {Y : Type u} (d : ∀ n : ℕ, ℕ → X (n+1) → X n)
  {a : ∀ n, X n → Y}

/-- Send labels to their augmentations, keeping coefficients. -/
def freeze (a : ∀ n, X n → Y) (n : ℕ) : Layers B X n → Fixed B Y n :=
  poly (RingHom.id _) (a n)

/-- Restore labels by their sections, keeping coefficients. -/
def restore (r : Retraction d a) (n : ℕ) : Fixed B Y n → Layers B X n :=
  poly (RingHom.id _) (r.s n)

/-- Evaluating the labels commutes with faces. -/
theorem freeze_action (r : Retraction d a) (n i : ℕ) (hi : i ≤ n+1) (x : Layers B X (n+1)) :
    freeze B a n (action B d n i x) = fixedFace B Y n i (freeze B a (n+1) x) := by
  rw [action_apply, fixedFace_apply]
  unfold freeze
  rw [poly_comp, poly_comp, show a n ∘ d n i = a (n+1) from funext (r.aug n i hi)]
  rfl

/-- Restoring the labels commutes with faces. -/
theorem action_restore (r : Retraction d a) (n i : ℕ) (hi : i ≤ n+1) (x : Fixed B Y (n+1)) :
    action B d n i (restore B d r (n+1) x) = restore B d r n (fixedFace B Y n i x) := by
  rw [action_apply, fixedFace_apply]
  unfold restore
  rw [poly_comp, poly_comp, show d n i ∘ r.s (n+1) = r.s n from funext (r.face n i hi)]
  rfl

/-- The next augmentation acts by evaluation on coefficients and by
the original augmentation on labels. -/
def nextAug (a : ∀ n, X n → Y) (n : ℕ) : Layers B X n → MvPolynomial Y B :=
  poly (evalRing B n) (a n)

/-- Evaluating first the labels and then the coefficients computes the augmentation. -/
theorem nextAug_eq (a : ∀ n, X n → Y) (n : ℕ) :
    nextAug B a n = project B Y n ∘ freeze B a n := by
  funext x
  rw [Function.comp_apply, project_apply]
  unfold nextAug freeze
  rw [poly_comp]
  rfl

/-- Coefficient evaluation is invariant under all faces. -/
theorem evalRing_face (n i : ℕ) : (evalRing B n).comp (face B n i) = evalRing B (n+1) :=
  congrArg AlgHom.toRingHom (pull_empty B _)

/-- The horizontal contraction passes through another polynomial layer,
including noninjective maps on the variables. -/
def nextLayer (r : Retraction d a) : Retraction (action B d) (nextAug B a) where
  s n := restore B d r n ∘ pick B Y n
  split n x := by
    have e (z : Fixed B Y n) : freeze B a n (restore B d r n z) = z := by
      unfold freeze restore
      rw [poly_comp, show a n ∘ r.s n = id from funext (r.split n)]
      exact poly_id _
    rw [nextAug_eq, Function.comp_apply, Function.comp_apply, e, project_pick]
  aug n i hi x := by
    rw [action_apply]
    unfold nextAug
    rw [poly_comp, evalRing_face, show a n ∘ d n i = a (n+1) from funext (r.aug n i hi)]
  face n i hi x := by
    rw [Function.comp_apply, Function.comp_apply, action_restore B d r n i hi, fixedFace_pick _ _ _ _ hi]
  path := by
    have p := through (d := action B d) (fixedStep B Y) (freeze B a) (restore B d r)
      (freeze_action B d r) (action_restore B d r)
    have e : (fun n => restore B d r n ∘ id ∘ freeze B a n) =
        rename B (X := X) (fun n => r.s n ∘ a n) := by
      funext n x
      simp only [Function.comp_apply, id_eq, restore, freeze, rename_apply, poly_comp]
      rfl
    rw [e] at p
    simp only [nextAug_eq]
    exact (move_path B d r).tail ⟨p⟩

end SHIGURE.Transitivity.Prism
