import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdStage

/-! # Splitting evaluation at a double polynomial stage (C.1)

Implementation notes. In each positive bidegree the upper algebra is polynomial over
a polynomial k-algebra. Naming every element would fail to preserve zero over a
nontrivial base. We name the two families of variables separately, extending first
over k and then over the resulting coefficient map. This keeps the tower used for
the transitivity comparison without reindexing variables by a disjoint union.
-/

noncomputable section
namespace SHIGURE.Transitivity.Third
open PolynomialResolution MvPolynomial
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A) (i j : ℕ)

/-- Lift the coefficients of the upper stage by naming the images of the
lower variables under the structure map of the tower. -/
private def liftCoeffs :
    stage B (i+1) →ₐ[k] stage (pair f (i+1) (j+1)).Q 1 :=
  aeval fun x : stage B i =>
    name (pair f (i+1) (j+1)).Q 0 ((pair f (i+1) (j+1)).base (name B i x))

/-- On coefficients, evaluation recovers the structure map of the tower. -/
private theorem liftCoeffs_spec :
    (evaluate (pair f (i+1) (j+1)).Q 0).comp (liftCoeffs f i j) =
      (pair f (i+1) (j+1)).base := by
  apply MvPolynomial.algHom_ext (σ := stage B i)
  intro x
  rw [AlgHom.comp_apply, liftCoeffs, aeval_X, evaluate_name]
  rfl

/-- The upper variables give the second family of generators in C.1. -/
private def liftNames (y : stage (target f (i+1)) j) :
    stage (pair f (i+1) (j+1)).Q 1 :=
  name (pair f (i+1) (j+1)).Q 0 (name (target f (i+1)) j y)

/-- Section of the additional free resolution for every unaugmented
vertex of the double resolution associated to the composite k → B → A. -/
def pairSection :
    (pair f (i+1) (j+1)).Q →ₐ[k] stage (pair f (i+1) (j+1)).Q 1 :=
  { eval₂Hom (liftCoeffs f i j).toRingHom (liftNames f i j) with
    commutes' := fun x =>
      (eval₂Hom_C (liftCoeffs f i j).toRingHom (liftNames f i j)
        (algebraMap k (stage B (i+1)) x)).trans ((liftCoeffs f i j).commutes x) }

/-- The two polynomial universal properties give the splitting required
by `sectionEdge` before the functor of absolute differentials is applied. -/
theorem pairSection_spec :
    (evaluate (pair f (i+1) (j+1)).Q 0).comp (pairSection f i j) =
      AlgHom.id k (pair f (i+1) (j+1)).Q := by
  apply AlgHom.coe_ringHom_injective
  apply stage_ring_ext (target f (i+1)) (n := j)
  · intro x
    exact (congrArg (evaluate (pair f (i+1) (j+1)).Q 0)
      (eval₂Hom_C (liftCoeffs f i j).toRingHom (liftNames f i j) x)).trans
        (DFunLike.congr_fun (liftCoeffs_spec f i j) x)
  · intro y
    exact (congrArg (evaluate (pair f (i+1) (j+1)).Q 0)
      (eval₂Hom_X' (liftCoeffs f i j).toRingHom (liftNames f i j) y)).trans
        (evaluate_name (pair f (i+1) (j+1)).Q 0 (name (target f (i+1)) j y))

end SHIGURE.Transitivity.Third
