import Formal.SHIGURE.Part4.Ariadne.AssemblyData

/-! # Recovery on shared vertices and on public edges in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Assembly
open Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
namespace Chart
variable (C : Chart k L H)

/-- The chart recovers the entire repair. -/
theorem get_put (A : LocalRepair H L.P C.U) : C.get.obj (C.put.obj A) = A :=
  (encode k C.lin L C.O C.U H C.fixed C.lift).left_inv A

/-- Both coordinates are recovered after decoding. -/
theorem put_get (p : C.Obj) : C.put.obj (C.get.obj p) = p :=
  Object.ext ((encode k C.lin L C.O C.U H C.fixed C.lift).right_inv p.point)

/-- Decoding a local arrow uses the given vertex automorphism. -/
theorem get_app {a b : C.Obj} (f : a ⟶ b) (x : C.U.vertices) :
    (C.get.map f).app x = R.vertical ((label f).val x) := rfl

/-- The original correction at an edge appearing outside the region. -/
theorem get_shared (a : C.Obj) (d : C.U.edges) (hd : d.val ∈ C.O) :
    C.value a d = (C.get.obj a).solve.h.val d := by
  have h := Partition.shared_value k L C.O C.U R (Space.correction k (C.get.obj a)) d hd
  exact (congrArg (fun p => C.value p d) (C.put_get a).symm).trans h

/-- The permission predicate reads the original candidate correction. -/
theorem get_candidate (a : C.Obj) (d : C.U.edges) (hd : d.val ∈ L.candidates) :
    C.value a d = (C.get.obj a).solve.h.val d := by
  have h := Partition.candidate_value k L C.O C.U R (Space.correction k (C.get.obj a)) d hd
  exact (congrArg (fun p => C.value p d) (C.put_get a).symm).trans h

end Chart
end SHIGURE.Ariadne.Assembly
