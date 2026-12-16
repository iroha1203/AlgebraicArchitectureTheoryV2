import Formal.SHIGURE.Part4.Ariadne.LocalArrowData

/-! # The square on a retained edge in (11.6)

Extend the vertex cochain only to apply Theorem 11.5 on that edge.
Both endpoints belong to the piece by closure. No assertion concerns
the differential on omitted edges.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W : Closed K} {H : Frame K R} {L : Layout K}
  {A A' A'' : LocalRepair H P U}

/-- The local comparison condition on any edge before imposing fixedness. -/
theorem local_square_iff (A A' : LocalRepair H P U) (b : U.C0 R) (e : U.edges) :
    A.op e.val ≫ R.act (b (U.dst e)) = R.act (b (U.src e)) ≫ A'.op e.val ↔
      A'.solve.h.val e = A.solve.h.val e + U.d0 R b e := by
  have h := R.square_edge_iff A.coord A'.coord (extend R.A U.vertices b) e.val
  rw [A.adjusted_coord, A'.adjusted_coord, extend_mem R.A b (U.dst e).property,
    extend_mem R.A b (U.src e).property] at h
  exact h

namespace LocalReident

/-- Each actual comparison gives a relative vertex cochain. -/
def vertex (f : LocalReident A A') : LocalKernel.C0 P U R := by
  refine ⟨fun x => (R.coordinates x.val).symm (Additive.ofMul (f.app x)),
    (mem_relative R.A P.vertices _).mpr ?_⟩
  intro x hx
  rw [f.fixed x hx]
  rfl

/-- Extract the translation by reading the actual squares. -/
def translate (f : LocalReident A A') : LocalTranslation A.solve A'.solve where
  value := f.vertex
  target := Subtype.ext (funext fun e =>
    (local_square_iff A A' f.vertex.val e).mp (f.square e))

/-- Every vertex cochain with the required differential gives a genuine comparison. -/
def ofTranslation (t : LocalTranslation A.solve A'.solve) : LocalReident A A' where
  app x := R.vertical (t.value.val x)
  fixed x hx := by
    rw [(mem_relative R.A P.vertices _).mp t.value.property x hx]
    rfl
  square e := (local_square_iff A A' t.value.val e).mpr
    (congrFun (congrArg Subtype.val t.target) e)

end LocalReident
end SHIGURE.Ariadne
