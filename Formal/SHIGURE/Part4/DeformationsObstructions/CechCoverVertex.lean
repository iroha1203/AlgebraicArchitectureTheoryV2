import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverFaces

/-! # From ordered simplices to the original indices of the cover -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)

/-- The degree-zero indices are precisely the members, counting repetitions. -/
def point : I ≃ Simplex I 0 where
  toFun i := OrderEmbedding.ofStrictMono (fun _ : Fin 1 => i)
    (by intro x y h; omega)
  invFun s := s 0
  left_inv _ := rfl
  right_inv s := by
    ext i
    exact congrArg s (show 0 = i by omega)

/-- A zero-simplex carries its actual cover member. -/
theorem overlap_vertex (s : Simplex I 0) : overlap U s = piece U (s 0) := by
  apply Subtype.ext
  ext x
  exact ⟨fun h => h 0,fun h i => by rw [show i = 0 by omega]; exact h⟩

/-- Every intersection lies in a member, even if the intersection is empty. -/
theorem exists_vertex (A : Region U) : ∃ s : Simplex I 0, A ≤ overlap U s := by
  obtain ⟨A,S,⟨i,hi⟩,rfl⟩ := A
  refine ⟨point i,fun _ hx _ => ?_⟩
  exact Set.mem_iInter₂.mp hx i hi

/-- A pair of strictly ordered indices as a one-simplex. -/
def pair {i j : I} (h : i < j) : Simplex I 1 :=
  OrderEmbedding.ofStrictMono (fun k : Fin 2 => if k = 0 then i else j) (by
    intro x y e
    have hx : x = 0 := by apply Fin.ext; change x.val = 0; omega
    have hy : y ≠ 0 := by intro a; exact (ne_of_lt e) (hx.trans a.symm)
    simp [hx,hy,h])

/-- The first face reads the second index. -/
theorem pair_zero {i j : I} (h : i < j) : face (pair h) 0 = point j := by
  ext k
  rw [show k = 0 by omega]
  rfl

/-- The second face reads the first index. -/
theorem pair_one {i j : I} (h : i < j) : face (pair h) 1 = point i := by
  ext k
  rw [show k = 0 by omega]
  rfl

end SHIGURE.Cech
