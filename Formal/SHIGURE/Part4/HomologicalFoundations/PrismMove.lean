import Formal.SHIGURE.Part4.HomologicalFoundations.PrismRename
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismSigma

/-! # Moving the variables of the coefficient resolution (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open PolynomialResolution CategoryTheory
universe u

variable {k : Type u} [CommRing k] (B : CommAlgCat.{u} k)
  {X : ℕ → Type u} {Y : Type u} (d : ∀ n : ℕ, ℕ → X (n+1) → X n)
  {a : ∀ n, X n → Y}

/-- The horizontal module of labels at the next polynomial stage. -/
abbrev Layers (X : ℕ → Type u) (n : ℕ) := MvPolynomial (X n) (stage B (n+1))

/-- Faces act on coefficients and variables simultaneously. -/
def action (n i : ℕ) : Layers B X (n+1) → Layers B X n := poly (face B n i) (d n i)

/-- Evaluate a horizontal face by changing coefficients and labels. -/
theorem action_apply (n i : ℕ) (x : Layers B X (n+1)) :
    action B d n i x = poly (face B n i) (d n i) x := rfl

/-- Change labels keeping coefficients fixed. -/
def rename (F : ∀ n, X n → X n) (n : ℕ) : Layers B X n → Layers B X n :=
  poly (RingHom.id _) (F n)

/-- Evaluating a relabelling fixes all coefficients. -/
theorem rename_apply (F : ∀ n, X n → X n) (n : ℕ) (x : Layers B X n) :
    rename B F n x = poly (RingHom.id _) (F n) x := rfl

/-- Lift one piecewise homotopy on the labels using the ordinary
degeneracies on the coefficients, which preserve all finite sums. -/
def move {F G : ∀ n, X n → X n} (p : Step d F G) :
    Step (action B d) (rename B F) (rename B G) where
  h n i := poly (deg B n i) (p.h n i)
  start n x := by
    unfold action rename
    rw [poly_comp, face_deg_start, show d n 0 ∘ p.h n 0 = F n from funext (p.start n)]
  finish n x := by
    unfold action rename
    rw [poly_comp, face_deg_finish,
      show d n (n+1) ∘ p.h n n = G n from funext (p.finish n)]
  inner n i hi x := by
    unfold action
    rw [poly_comp, poly_comp, face_deg_inner B n i hi,
      show d n (i+1) ∘ p.h n i = d n (i+1) ∘ p.h n (i+1) from funext (p.inner n i hi)]
  low n i j hji hi x := by
    unfold action
    rw [poly_comp, poly_comp, face_deg_low B n i j hji hi,
      show d (n+1) j ∘ p.h (n+1) (i+1) = p.h n i ∘ d n j from funext (p.low n i j hji hi)]
  high n i j hij hj x := by
    unfold action
    rw [poly_comp, poly_comp, face_deg_high B n i j hij hj,
      show d (n+1) (j+2) ∘ p.h (n+1) i = p.h n i ∘ d n (j+1) from funext (p.high n i j hij hj)]

/-- A sequence of prisms lifts to the next layer by moving only variables. -/
theorem move_path (r : Retraction d a) :
    Path (action B d) (fun _ => id) (rename B (fun n => r.s n ∘ a n)) := by
  have h {F G : ∀ n, X n → X n} (e : Path d F G) :
      Path (action B d) (rename B F) (rename B G) := by
    induction e with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail (he.map (move B d))
  have hi : rename B (X := X) (fun _ => id) = fun _ => id :=
    funext fun _ => funext fun x => poly_id x
  exact hi ▸ h r.path

end SHIGURE.Transitivity.Prism
