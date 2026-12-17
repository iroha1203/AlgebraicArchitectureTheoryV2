import Formal.SHIGURE.Part4.DeformationsObstructions.SiteCochains
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffSigns

/-! # Cancellation on products over an arbitrary site -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) (M : Cᵒᵖ ⥤ Ab.{t})

/-- Evaluate on a tuple with its map from the full product. -/
def restrict (x : Cochains N M n) (s : Fin (n+3) → I)
    (q : Σ b : Fin (n+1) → I, N.obj s ⟶ N.obj b) : M.obj (op (N.obj s).left) :=
  M.map q.2.left.op (x q.1)

/-- Expand the inner differential along one of the projections. -/
theorem expand (x : Cochains N M n) (s : Fin (n+3) → I) (i : Fin (n+3)) :
    component N M s i (delta N M n x) =
      ∑ j : Fin (n+2), (-1 : ℤ)^j.val • restrict N M x s
        ⟨face (face s i) j,N.omitAt s i ≫ N.omitAt (face s i) j⟩ := by
  change (M.map (N.omitAt s i).left.op).hom (delta N M n x (face s i)) = _
  rw [delta_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  unfold restrict
  rw [Over.comp_left,op_comp,M.map_comp]
  rfl

/-- For the abelian presheaf in Section 12.7, functoriality alone makes the two orders of
omitting two distinct positions cancel in each entry. -/
theorem square (x : Cochains N M n) : delta N M (n+1) (delta N M n x) = 0 := by
  funext s
  rw [delta_apply]
  simp_rw [expand, Finset.smul_sum]
  exact Cech.cancel_faces (fun i j => restrict N M x s
    ⟨face (face s i) j,N.omitAt s i ≫ N.omitAt (face s i) j⟩)
    fun i j => congrArg (restrict N M x s) (N.twice s i j)

end SHIGURE.SiteCech
