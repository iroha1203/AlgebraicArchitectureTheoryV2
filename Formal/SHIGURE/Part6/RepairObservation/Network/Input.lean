import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-! # Actual families with a common tower in Construction 21.1

## Implementation notes

The selections and comparison frames are the original ones of Setting
11.1. Keeping the tower and the vertex objects fixed gives the very same
projection kernels for every parameter. The equality of edge transports,
affine dependence, fixed laws and three-cell equalities are separate
conditions on this data. No reference point solving the repair equation
is required.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]

/-- Construction 21.1. Vary the actual selections and face comparisons,
retaining the common projection and its vertex kernels. -/
structure InputFamily (P : Type a) (K : Cells.{u,v,s,r} V) (p : E ⥤ B)
    (q : B ⥤ D) (X : V → E) where
  /-- The original operations, core reselections, and reference lifts. -/
  op : P → Selection p q X
  /-- The designated actual comparisons, with their projected face laws. -/
  frame : ∀ v, Frame K (op v)

namespace InputFamily
variable {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K) (v : P)

/-- The three-cell assumption of Setting 11.1 is imposed on actual
comparisons. It yields closure of the measured defect at every input. -/
theorem closed (coherent : ∀ u, (F.frame u).Coherent) :
    (F.op v).d2 K (F.frame v).delta = 0 := (F.frame v).closed (coherent v)

/-- The relative condition means exactly the fixed laws at this input. -/
theorem fixed_iff :
    L.P.Fixed (F.frame v) ↔ (F.frame v).delta ∈ L.P.rel2 (F.op v) :=
  L.P.fixed_iff (F.frame v)

variable [Zero P]

/-- The original arrays use the same kernels at all parameters. The
subgroup defining the allowed corrections is unchanged as well. -/
theorem mem_edges_iff (S : Set L.Candidate) (h : (F.op 0).C1) :
    h ∈ L.C1 (F.op v) S ↔ h ∈ L.C1 (F.op 0) S := Iff.rfl

/-- The fixed relative target is common even for varying fixed operations. -/
theorem mem_faces_iff (c : (F.op 0).C2 K) :
    c ∈ L.P.rel2 (F.op v) ↔ c ∈ L.P.rel2 (F.op 0) := Iff.rfl

/-- A specified affine intercept is necessarily the defect of the
origin. This justifies normalizing the affine input hypothesis at zero. -/
theorem intercept {c : (F.op 0).C2 K} {T : P → (F.op 0).C2 K}
    (zero : T 0 = 0) (aff : ∀ u, (F.frame u).delta = c + T u) :
    (F.frame 0).delta = c := by
  rw [aff, zero, add_zero]

end InputFamily
end SHIGURE.Ariadne
