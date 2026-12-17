import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowRead

/-! # Restricting cell coordinates along faces in Section 12.4

The product description after (12.3) lets us extend a local tuple by zero.
Naturality of the global projections then determines all face restrictions.
-/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Cone
universe u v w t z r
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {M : Coeff.{u,v,w} U} {Y : Ab.{r}} {cut : ∀ A, Y →+ sections M A} {n : ℕ}

namespace Coordinates
variable (P : Coordinates.{u,v,w,t,z,r} M Y cut)

include P in
/-- In a product row every section on an intersection comes from a global
tuple, with zero in all cells missing from the intersection. -/
theorem cut_surjective (s : Simplex I n) : Function.Surjective (cut (overlap U s)) := by
  classical
  intro x
  refine ⟨P.ambient.symm (fun j =>
    if h : Supported (P.support j) s then P.piece s x ⟨j,h⟩ else 0), ?_⟩
  apply (P.piece s).injective
  funext j
  rw [P.project, AddEquiv.apply_symm_apply, dif_pos j.property]

/-- The cell retained by an intersection has the same value on the face
before restriction. This follows from naturality for global tuples. -/
theorem piece_res_face (s : Simplex I (n+1)) (k : Fin (n+2))
    (x : sections M (overlap U (face s k))) (j : P.J) (hs : Supported (P.support j) s) :
    P.piece s (res M (face_le U s k) x) ⟨j,hs⟩ =
      P.piece (face s k) x ⟨j,hs.face k⟩ := by
  obtain ⟨y,rfl⟩ := P.cut_surjective (face s k) x
  rw [P.natural, P.project, P.project]

end Coordinates

end SHIGURE.Cech
