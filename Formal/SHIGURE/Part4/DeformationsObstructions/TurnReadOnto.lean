import Formal.SHIGURE.Part4.DeformationsObstructions.TurnReadData

/-! # Second completeness test for the generated quotient in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable [NeZero m] (U : I → Set (V ⊕ E)) (X : (Region U)ᵒᵖ)
open FreeAbelianGroup

/-- Turn the residue at each vertex into a genuine permutation.
Uniformity follows from the independent equation quotient. -/
def realizeResidue (q : (equations m U).Ring X) : atoms m X.unop.val :=
  ⟨fun i => turn ((residues m U X q).val i),
    fun i j => congrArg turn ((residues m U X q).property i j)⟩

/-- Even a single supported operation realizes the given equation class. -/
theorem chi_realize (q : (equations m U).Ring X) :
    (reading m U).chi X (realizeResidue U X q) = q := by
  apply (residues m U X).injective
  apply Subtype.ext
  funext i
  rw [chi_apply]
  exact atZero_turn _

/-- The second completeness test holds for the actual extension on words. -/
theorem onto : Function.Surjective ((reading m U).extend X) := by
  intro q
  refine ⟨of (realizeResidue U X q),?_⟩
  rw [Saga.Reading.extend_of,chi_realize]

end Graph
end SHIGURE.Rotation
