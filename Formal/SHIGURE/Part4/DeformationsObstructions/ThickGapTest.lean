import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTorsor
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGaugeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickObstructionTest

/-! # Distinct components of the same reduced affine family (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test
open SquareZero CategoryTheory

/-- Freeness for the two named loop edges. -/
local instance gapFree : ∀ x, Module.Free ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Free ℤ ℤ)

/-- Take all reference operations without pinning any vertex. -/
def initial : unchanged.Actual loose Set.univ :=
  ⟨unchanged.lift,fun _ _ => rfl,fun _ _ => zero_add _⟩

/-- The same reduced operations with the infinitesimal added on every loop. -/
def modified : unchanged.Actual loose Set.univ :=
  ⟨unchanged.lifts (fun _ => (1 : ℤ) ⊗ₜ[ℤ] two),
    fun _ h => h.elim (fun p => p.elim) (fun ⟨_,p,_⟩ => (p trivial).elim),
    fun _ _ => zero_add _⟩

/-- Actual reidentification cannot absorb the change on the identity loop. -/
theorem distinct_components :
    Difference.component modified ≠ Difference.component initial := by
  intro h
  obtain ⟨b⟩ := Groupoid.isIsomorphic_iff_nonempty_hom.mp (Quotient.exact h.symm)
  exact no_square b.val b.property.2

/-- The nonzero class translates one actual component to the other. -/
theorem moves :
    let gap := unchanged.gapD loose Set.univ (fun _ => rfl) modified initial
    let T := unchanged.deformationTorsor loose Set.univ (fun _ => rfl) ⟨initial⟩
    gap ≠ 0 ∧ T.vadd gap (Difference.component initial) = Difference.component modified := by
  have e := (unchanged.deformationTorsor loose Set.univ (fun _ => rfl) ⟨initial⟩).vsub_vadd'
    (Difference.component modified) (Difference.component initial)
  refine ⟨?_,e⟩
  intro z
  apply distinct_components
  exact e.symm.trans (by
    rw [unchanged.deformation_sub,z]
    exact (unchanged.deformationTorsor loose Set.univ (fun _ => rfl) ⟨initial⟩).zero_vadd _)

end Test

end SHIGURE.AffineReduction
