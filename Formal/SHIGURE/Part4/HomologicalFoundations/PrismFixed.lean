import Formal.SHIGURE.Part4.HomologicalFoundations.PrismPoint
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismRename

/-! # The coefficient prism with fixed labels (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open PolynomialResolution CategoryTheory
universe u

variable {k : Type u} [CommRing k] (B : CommAlgCat.{u} k) (Y : Type u)

/-- Polynomial ring over each resolution term with the same variables. -/
abbrev Fixed (n : ℕ) := MvPolynomial Y (stage B (n+1))

/-- The horizontal faces when all labels have already been identified. -/
def fixedFace (n i : ℕ) : Fixed B Y (n+1) → Fixed B Y n := poly (face B n i) id

/-- A fixed-label face only applies the ring map to coefficients. -/
theorem fixedFace_apply (n i : ℕ) (x : Fixed B Y (n+1)) :
    fixedFace B Y n i x = poly (face B n i) id x := rfl

/-- With the labels fixed, each coefficient can be lifted separately. -/
def pick (n : ℕ) : MvPolynomial Y B → Fixed B Y n :=
  coeffMap (chosen B (n+1)) (chosen_zero B (n+1))

/-- Evaluation of the coefficients at a fixed simplicial degree. -/
def evalRing (n : ℕ) : stage B (n+1) →+* B := (pull B (empty (n+1))).toRingHom

/-- Evaluate the coefficients while keeping the labels fixed. -/
def project (n : ℕ) : Fixed B Y n → MvPolynomial Y B :=
  poly (evalRing B n) id

/-- The projection evaluates coefficients and leaves variables alone. -/
theorem project_apply (n : ℕ) (x : Fixed B Y n) :
    project B Y n x = poly (evalRing B n) id x := rfl

/-- The chosen coefficient lifts are a section. -/
theorem project_pick (n : ℕ) (x : MvPolynomial Y B) : project B Y n (pick B Y n x) = x := by
  apply MvPolynomial.ext
  intro m
  rw [project, pick, coeff_poly_id, coeff_coeffMap]
  exact chosen_split B _ _

/-- The chosen coefficient lifts commute with all faces. -/
theorem fixedFace_pick (n i : ℕ) (hi : i ≤ n+1) (x : MvPolynomial Y B) :
    fixedFace B Y n i (pick B Y (n+1) x) = pick B Y n x := by
  apply MvPolynomial.ext
  intro m
  simp only [fixedFace, pick, coeff_poly_id, coeff_coeffMap]
  exact drop_chosen B (n+1) i hi _

/-- The pointed prism acts on each coefficient. No additivity of the
pointed section is needed since the variables are fixed. -/
def fixedStep : Step (fixedFace B Y) (fun _ => id)
    (fun n => pick B Y n ∘ project B Y n) where
  h n i := coeffMap (cone B (n+1) i) (cone_zero B (n+1) i)
  start n x := by
    apply MvPolynomial.ext
    intro m
    simp only [fixedFace, coeff_poly_id, coeff_coeffMap, id_eq]
    exact (pointed B).start n _
  finish n x := by
    apply MvPolynomial.ext
    intro m
    simp only [fixedFace, coeff_poly_id, coeff_coeffMap, Function.comp_apply, pick, project]
    exact (pointed B).finish n _
  inner n i hi x := by
    apply MvPolynomial.ext
    intro m
    simp only [fixedFace, coeff_poly_id, coeff_coeffMap]
    exact (pointed B).inner n i hi _
  low n i j hji hi x := by
    apply MvPolynomial.ext
    intro m
    simp only [fixedFace, coeff_poly_id, coeff_coeffMap]
    exact (pointed B).low n i j hji hi _
  high n i j hij hj x := by
    apply MvPolynomial.ext
    intro m
    simp only [fixedFace, coeff_poly_id, coeff_coeffMap]
    exact (pointed B).high n i j hij hj _

end SHIGURE.Transitivity.Prism
