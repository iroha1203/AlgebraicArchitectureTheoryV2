import Formal.SHIGURE.Part6.RepairObservation.Network.Differentials

/-! # Identifying the actual reidentification groups of (21.1)

## Implementation notes

Transport between the two subgroups preserves every vertex label.
The effect of this identification on the differential follows on
ambient arrays, so no choice of a splitting is required.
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

variable (L : Layout K) (S : Set L.Candidate) (v : P)

/-- Keep all vertex labels on passing to the input-specific subgroup. -/
def onVertices (b : L.C0 (F.op 0) S) : L.C0 (F.op v) S :=
  ⟨b.val, (F.mem_vertices_iff same L S v b.val).mpr b.property⟩

/-- Keep all vertex labels on returning to the origin. -/
def fromVertices (b : L.C0 (F.op v) S) : L.C0 (F.op 0) S :=
  ⟨b.val, (F.mem_vertices_iff same L S v b.val).mp b.property⟩

/-- The comparison preserves the original vertex differential. -/
theorem onVertices_d0 (b : L.C0 (F.op 0) S) :
    (L.d0 (F.op v) S (F.onVertices same L S v b)).val = (L.d0 (F.op 0) S b).val :=
  F.vertex_eq same v b.val

/-- Return of vertex labels preserves the original vertex differential. -/
theorem fromVertices_d0 (b : L.C0 (F.op v) S) :
    (L.d0 (F.op 0) S (F.fromVertices same L S v b)).val = (L.d0 (F.op v) S b).val :=
  (F.vertex_eq same v b.val).symm

end SHIGURE.Ariadne.InputFamily
