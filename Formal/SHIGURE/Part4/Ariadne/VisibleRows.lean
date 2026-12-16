import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Independent affine equations for the public relation in Theorem 11.7

## Implementation notes

The range of the transpose is the row space, without choosing coordinates
on the target. Evaluating the rows at one solution supplies the affine
constants, so every linear dependence also holds on the right hand side.
-/

noncomputable section
namespace SHIGURE.Ariadne.Visible
open Module
universe o v w
variable {k : Type o} [Field k] {Z : Type v} {Y : Type w}
  [AddCommGroup Z] [Module k Z] [AddCommGroup Y] [Module k Y]
  (T : Z →ₗ[k] Y) [FiniteDimensional k Z]

/-- The number of rows after choosing a basis in the row space. -/
abbrev count := finrank k (LinearMap.range T.dualMap)

/-- Choose a basis of the image of the transpose over the given field. -/
def rowBasis : Basis (Fin (count T)) k (LinearMap.range T.dualMap) := by
  letI : Module.Free k (LinearMap.range T.dualMap) :=
    Module.Free.of_divisionRing k (LinearMap.range T.dualMap)
  exact finBasis k _

/-- The selected functionals on the original public space. -/
def row (i : Fin (count T)) : Dual k Z :=
  (rowBasis T i).val

/-- No more equations than public coordinates are needed. -/
theorem count_le : count T ≤ finrank k Z :=
  (LinearMap.range T.dualMap).finrank_le.trans_eq Subspace.dual_finrank_eq

/-- Including a basis of a subspace gives an independent family in the ambient space. -/
theorem independent_subspace {M : Type*} [AddCommGroup M] [Module k M]
    {ι : Type*} (W : Submodule k M) (b : Basis ι k W) :
    LinearIndependent k (fun i => (b i).val) :=
  b.linearIndependent.map' W.subtype W.ker_subtype

/-- The linear parts are independent in the full dual of the public space. -/
theorem independent : LinearIndependent k (row T) :=
  independent_subspace (LinearMap.range T.dualMap) (rowBasis T)

/-- For consistent data, equality on the selected rows implies equality
on every row and hence equality in the quotient. -/
theorem rows_iff (x z : Z) : T z = T x ↔ ∀ i, row T i z = row T i x := by
  let W := LinearMap.range T.dualMap
  constructor
  · intro h i
    obtain ⟨f, hf⟩ := (rowBasis T i).property
    change T.dualMap f = row T i at hf
    rw [← hf, LinearMap.dualMap_apply, LinearMap.dualMap_apply, h]
  · intro h
    have he : (Dual.eval k Z z).comp W.subtype = (Dual.eval k Z x).comp W.subtype :=
      (rowBasis T).ext h
    apply Module.eval_apply_injective k
    exact LinearMap.ext fun f => LinearMap.congr_fun he ⟨T.dualMap f, f, rfl⟩

end SHIGURE.Ariadne.Visible
