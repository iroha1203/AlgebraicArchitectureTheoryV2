import Formal.SHIGURE.Part6.RepairObservation.Network.Paths
import Formal.SHIGURE.Part4.Ariadne.ScopeComplex

/-! # Why one scoped differential suffices for the family in (21.1)

## Implementation notes

Only transport on single edges is required to agree between selections.
Induction on typed paths yields equality of their correction terms. The
same common transport identifies the vertex subgroups by their defining
inverse-image condition, without imposing any extra endpoint restrictions.
-/

noncomputable section
namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} [Zero P] (F : InputFamily P K p q X)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)

include same

/-- The same reidentification effects occur for all reference operations. -/
theorem vertex_eq (v : P) (b : (F.op 0).C0) :
    (F.op v).d0 b = (F.op 0).d0 b := by
  funext e
  exact congrArg (fun a : (F.op 0).A e.2.1 => b e.2.1 - a) (same v e (b e.1))

variable (L : Layout K) (S : Set L.Candidate) (v : P)

/-- The reidentification subgroup consists of all relative labels whose
differentials lie in the allowed edge subgroup of (11.4). -/
theorem mem_vertices_iff (b : (F.op 0).C0) :
    b ∈ L.C0 (F.op v) S ↔ b ∈ L.C0 (F.op 0) S := by
  exact and_congr Iff.rfl
    (Iff.of_eq (congrArg (fun h : (F.op 0).C1 => h ∈ L.C1 (F.op 0) S)
      (F.vertex_eq same v b)))

end SHIGURE.Ariadne.InputFamily
