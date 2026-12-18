import Formal.SHIGURE.Part4.DeformationsObstructions.PatchRing

/-! # The chosen Jacobian minor in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V U : Type v} {n : ℕ}
  (F : Fin n → MvPolynomial V B) (e : (Fin n ⊕ U) ≃ V)
  {R : Type w} [CommRing R] [Algebra B R]

/-- Full Jacobian of the system at a test point. -/
def full (x : V → R) : Matrix (Fin n) V R :=
  Matrix.of fun i j => aeval x (pderiv j (F i))

/-- The minor using the columns indexed by the dependent variables. -/
def minor (x : V → R) : R :=
  ((full F x).submatrix id (fun j => e (Sum.inl j))).det

/-- Evaluation of individual entries. -/
theorem full_apply (x : V → R) (i : Fin n) (j : V) :
    full F x i j = aeval x (pderiv j (F i)) := rfl

/-- The element inverted in the chart. -/
def delta : Base F := minor F e (coords F)

/-- Any algebra map sends the chosen element to the corresponding minor. -/
theorem map_delta (g : Base F →ₐ[B] R) :
    g (delta F e) = minor F e (g ∘ coords F) := by
  rw [delta,minor,minor,AlgHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change g (aeval (coords F) _) = aeval (g ∘ coords F) _
  have h : g.comp (aeval (coords F)) = aeval (g ∘ coords F) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  exact DFunLike.congr_fun h _

end SHIGURE.SmoothPatch
