import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverReconstruct

/-! # Symbolic restoration of the actual operations in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber Assembly CategoryTheory Quiver
universe l o u v w t i j m n s r y
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  {P : Type y} [AddCommGroup P] [Module k P]
variable (C : J → Plan k L R P) (v : P)
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (e : L.P.Fixed H)
  (eqn : ∀ i, atValue (C i).sys (C i).par v =
    actual k lin L (C i).O (C i).U H e)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))

variable {S : Set L.Candidate}

/-- Theorem 11.11. Substitute into (11.9) and adjust the reference
operation. The result is the decoded operation even on private edges. -/
theorem operation_eq (a : Family C v S) (i : J) (d : (C i).U.edges) :
    ((decode C v lin e eqn outside cover S).obj a).op d.val =
      R.base d.val ≫ R.act ((correction (C i) v (a.point i)).val d) := by
  rw [decode_operation, ← correction_eq C v lin e eqn i (a.point i)]
  let A := (chart C v lin e eqn i).get.obj ((localEval C v lin e eqn i).obj (a.point i))
  exact (congrFun A.adjusted_cut_coord d.val).symm.trans
    ((C i).U.adjusted_apply R ((C i).U.cut1 R A.coord) d)

include lin e eqn outside cover in
/-- At any two occurrences the two symbolic formulas yield the
same actual arrow. This also compares their internal reconstructions. -/
theorem same_operation (a : Family C v S) (i j : J) (d : Edge V)
    (hi : d ∈ (C i).U.edges) (hj : d ∈ (C j).U.edges) :
    R.base d ≫ R.act ((correction (C i) v (a.point i)).val ⟨d, hi⟩) =
      R.base d ≫ R.act ((correction (C j) v (a.point j)).val ⟨d, hj⟩) :=
  (operation_eq C v lin e eqn outside cover a i ⟨d, hi⟩).symm.trans
    (operation_eq C v lin e eqn outside cover a j ⟨d, hj⟩)

end SHIGURE.Ariadne.Symbolic
