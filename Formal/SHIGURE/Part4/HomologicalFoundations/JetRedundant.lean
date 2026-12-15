import Formal.SHIGURE.Part4.HomologicalFoundations.JetResidual
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareClass

/-!
# The redundant cubic equation in Example 12.3

Implementation notes. Use the quotient map from k[X] itself. Its conormal
module retains the syzygy between the two equations, which would be lost
by treating the list of residuals as a free pair. The map of extensions
evaluates both equations at the same lift in the ring modulo X³.
-/

noncomputable section
namespace SHIGURE.Jet
open Polynomial Algebra Algebra.Extension
universe u v
variable (k : Type u) [CommRing k]

/-- The one-variable presentation in Example 12.3 with the quadratic Law. -/
def squarePresentation : Extension.{u} k (RingAt k 2) :=
  Extension.ofSurjective (AdjoinRoot.mkₐ ((X : k[X]) ^ 2)) AdjoinRoot.mk_surjective

/-- The relation ideal of the quadratic presentation over any base ring. -/
theorem squarePresentation_ker :
    (squarePresentation k).ker = Ideal.span {(X : k[X]) ^ 2} :=
  Ideal.mk_ker

/-- Adding the cubic equation generates the same ideal in Example 12.3. -/
theorem redundant_span :
    Ideal.span {(X : k[X]) ^ 2, X ^ 3} = (squarePresentation k).ker := by
  rw [squarePresentation_ker, Ideal.span_pair_eq_span_left_iff_dvd]
  exact pow_dvd_pow X (by decide : 2 ≤ 3)

/-- The original generator as an element of the relation ideal. -/
def squareRelation : (squarePresentation k).ker :=
  ⟨(X : k[X]) ^ 2, AdjoinRoot.mk_self (f := (X : k[X]) ^ 2)⟩

/-- The redundant generator in the very same ideal. -/
def cubeRelation : (squarePresentation k).ker :=
  ⟨(X : k[X]) ^ 3, AdjoinRoot.mk_eq_zero.mpr (pow_dvd_pow (X : k[X]) (by decide : 2 ≤ 3))⟩

/-- Example 12.3, the relation in I/I² with its quotient-ring action. -/
theorem redundant_relation :
    eps k 2 • Cotangent.mk (squareRelation k) = Cotangent.mk (cubeRelation k) := by
  let t : (squarePresentation k).Ring := X
  have he : t • squareRelation k = cubeRelation k := by
    apply Subtype.ext
    change (X : k[X]) * (X : k[X]) ^ 2 = (X : k[X]) ^ 3
    exact (pow_succ' X 2).symm
  change algebraMap (squarePresentation k).Ring (RingAt k 2) t • _ = _
  rw [← he, map_smul, algebraMap_smul]

/-- Every linear residual in (12.1) must respect the relation of Example 12.3. -/
theorem redundant_residual {M : Type v} [AddCommGroup M] [Module (RingAt k 2) M]
    (r : (squarePresentation k).Cotangent →ₗ[RingAt k 2] M) :
    eps k 2 • r (Cotangent.mk (squareRelation k)) = r (Cotangent.mk (cubeRelation k)) := by
  rw [← map_smul, redundant_relation]

/-- The extension in Example 12.3 with the section supplied by surjectivity. -/
def reductionExtension : Extension.{u} k (RingAt k 2) :=
  Extension.ofSurjective (reduce k) (reduce_surjective k)

/-- Evaluating X at a lift of ε gives a morphism over the reduced point. -/
def squareAmbient (y : RingAt k 3) (hy : reduce k y = eps k 2) :
    (squarePresentation k).Hom (reductionExtension k) where
  toRingHom := (aeval y : k[X] →ₐ[k] RingAt k 3).toRingHom
  toRingHom_algebraMap c := (aeval y : k[X] →ₐ[k] RingAt k 3).commutes c
  algebraMap_toRingHom p := by
    change reduce k (aeval y (p : k[X])) = AdjoinRoot.mk (X ^ 2) p
    rw [← aeval_algHom_apply, hy]
    exact AdjoinRoot.aeval_eq _

/-- For every lift in Example 12.3 the same conormal map gives ε² and zero
when its values are read in the actual square-zero kernel of Theorem 12.2. -/
theorem squareAmbient_residuals (y : RingAt k 3) (hy : reduce k y = eps k 2) :
    let r := Cotangent.map (squareAmbient k y hy)
    let i := SquareZero.includeCoeff (E := reductionExtension k) (reduce_square k)
    i (r (Cotangent.mk (squareRelation k))) = eps k 3 ^ 2 ∧
      i (r (Cotangent.mk (cubeRelation k))) = 0 := by
  constructor
  · refine (SquareZero.residual_mk (E := reductionExtension k) (reduce_square k) (squareAmbient k y hy)
      (squareRelation k)).trans ?_
    change aeval y ((X : k[X]) ^ 2) = eps k 3 ^ 2
    rw [map_pow, aeval_X, lift_square k hy]
  · refine (SquareZero.residual_mk (E := reductionExtension k) (reduce_square k) (squareAmbient k y hy)
      (cubeRelation k)).trans ?_
    change aeval y ((X : k[X]) ^ 3) = 0
    rw [map_pow, aeval_X, lift_cube k hy]

end SHIGURE.Jet
