import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelMinors
import Formal.SHIGURE.Part6.RepairObservation.Charts.Bases

/-!
# The shift test in local coordinates

On a pivot open of Theorem 23.10 the two conditions on a shifted
matrix are equations in the localized ring. The projection and
inclusion use the pivot inverse of Part 6, whose coefficients are
entries of the adjugate divided by the invertible determinant.

## Implementation notes

The two projectors split off the kernel and the image. Testing their
composites is equivalent to testing the actual submodules. For the
kernel we also display the equivalent finite test on the explicit
basis indexed by the nonpivot columns.
-/

namespace SHIGURE.MinimalScheme.HankelChart

open Matrix SHIGURE.RepairCharts

noncomputable section

variable {R : Type*} [CommRing R] {I : Type*} {J : Type*}
variable {I' : Type*} {J' : Type*} {r r' : ℕ}
variable {A : Matrix I J R} {B : Matrix I' J' R}
variable {p : Pivot I J r} {p' : Pivot I' J' r'}

/-- The quotient section followed by the whole matrix is the image inclusion. -/
theorem mul_rightInverse [Fintype J] [DecidableEq J] (h : p.Valid A) :
    A * rightInverse p A = inclusion p A := by
  have he := congrArg (fun M => M * rightInverse p A) (inclusion_projection h)
  simpa only [Matrix.mul_assoc, projection_rightInverse h, Matrix.mul_one] using he.symm

/-- Reading the selected output rows of the whole matrix gives the projection. -/
theorem retraction_mul [Fintype I] [DecidableEq I] (h : p.Valid A) :
    retraction (R := R) p * A = projection p A := by
  have he := congrArg (fun M => retraction (R := R) p * M) (inclusion_projection h)
  simpa only [← Matrix.mul_assoc, retraction_inclusion h, Matrix.one_mul] using he.symm

variable [Fintype J]

/-- The kernel condition is precisely the family of equations obtained by
applying the shifted matrix to the explicit free-column lifts. -/
theorem kills_iff_basis [DecidableEq J] (h : p.Valid A) (G : Matrix I' J R) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker G.mulVecLin ↔
      ∀ j : p.Free, G *ᵥ p.liftFree A (Pi.single j 1) = 0 := by
  constructor
  · intro hk j
    exact hk (show p.liftFree A (Pi.single j 1) ∈ LinearMap.ker A.mulVecLin from
      p.liftFree_kernel A h _)
  · intro ht
    let f := G.mulVecLin.comp (LinearMap.ker A.mulVecLin).subtype
    have he : f = 0 := by
      apply (p.kernelBasis A h).ext
      intro j
      change G *ᵥ (p.kernelBasis A h j).val = 0
      rw [p.kernelBasis_apply]
      exact ht j
    intro x hx
    exact LinearMap.congr_fun he ⟨x, hx⟩

/-- Killing the kernel is one matrix equation on the whole free input module. -/
theorem kills_iff_equation [DecidableEq J] (h : p.Valid A) (G : Matrix I' J R) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker G.mulVecLin ↔
      G * rightInverse p A * projection p A = G := by
  constructor
  · intro hk
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hz : x - (rightInverse p A * projection p A) *ᵥ x ∈
        LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, mul_rightInverse h,
        inclusion_projection h, sub_self]
    have he := hk hz
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, sub_eq_zero] at he
    exact he.symm
  · intro he x hx
    change A *ᵥ x = 0 at hx
    change G *ᵥ x = 0
    have hz : projection p A *ᵥ x = 0 := by
      change A.submatrix p.row id *ᵥ x = 0
      funext i
      exact congrFun hx (p.row i)
    rw [← he, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

variable [Fintype I'] [DecidableEq I']

/-- Landing in the image is precisely the vanishing of the complementary
output projection, written as an equality in the coefficient ring. -/
theorem lands_iff_equation [Fintype J'] [DecidableEq J'] (h : p'.Valid B) (G : Matrix I' J R) :
    LinearMap.range G.mulVecLin ≤ LinearMap.range B.mulVecLin ↔
      inclusion p' B * retraction p' * G = G := by
  constructor
  · intro hi
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    obtain ⟨y, hy⟩ := hi (show G.mulVecLin x ∈ LinearMap.range G.mulVecLin from ⟨x, rfl⟩)
    change B *ᵥ y = G *ᵥ x at hy
    rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      retraction_mul h, inclusion_projection h]
  · rintro he _ ⟨x, rfl⟩
    refine ⟨rightInverse p' B *ᵥ (retraction p' *ᵥ (G *ᵥ x)), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      mul_rightInverse h, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he]

/-- Substituting the chart formula for the induced operation reproduces
the shifted map on all inputs. -/
theorem operation_equation [DecidableEq J] [Fintype J'] [DecidableEq J']
    (ha : p.Valid A) (hb : p'.Valid B) (G : Matrix I' J R)
    (hk : LinearMap.ker A.mulVecLin ≤ LinearMap.ker G.mulVecLin)
    (hi : LinearMap.range G.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    inclusion p' B * operation p p' A G * projection p A = G := by
  rw [inclusion_operation p A G ((lands_iff_equation hb G).mp hi)]
  exact (kills_iff_equation ha G).mp hk

end

end SHIGURE.MinimalScheme.HankelChart
