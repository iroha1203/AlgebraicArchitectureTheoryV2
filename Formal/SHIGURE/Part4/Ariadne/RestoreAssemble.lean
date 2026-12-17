import Formal.SHIGURE.Part4.Ariadne.RestoreData

/-! # Extending a prescribed tuple by always allowed corrections -/

noncomputable section
namespace SHIGURE.Ariadne.Restore
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space Demand
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

variable {H : Frame K R} (e : L.P.Fixed H) [Fintype L.Candidate]
  (y : ∀ d : L.Candidate, R.A d.val.2.1)
  (S : Set L.Candidate) (hy : ∀ d : L.Candidate, d ∉ S → y d = 0)
  (x : scope k L R ∅)

/-- Theorem 11.8. Insert the candidates alongside the always allowed part. -/
def combine : G1 k L.P R := x.val + insertAll k L R y

/-- Always allowed changes preserve each specified candidate entry. -/
theorem value (d : L.Candidate) :
    (combine k L R y x).val d.val = y d := by
  change x.val.val d.val + (insertAll k L R y).val d.val = y d
  rw [x.property d (Set.notMem_empty d), read_insertAll, zero_add]

/-- Theorem 11.8. The residual equation suffices to obtain a solution
of the original scoped problem with the specified values. -/
def solution (hy : ∀ d : L.Candidate, d ∉ S → y d = 0)
    (hx : D k L R lin x = residual k L R lin e y) : Solution H L S where
  h := ⟨(combine k L R y x).val, (mem_scope k L R S _).mp fun d hd =>
    (value k L R y x d).trans (hy d hd)⟩
  equation := by
    have eq : globalD1 k lin L.P (combine k L R y x) = -L.P.defect H e := by
      rw [combine, map_add, insertAll, map_sum]
      exact (eq_sub_iff_add_eq.mp hx)
    exact congrArg Subtype.val eq

end SHIGURE.Ariadne.Restore
