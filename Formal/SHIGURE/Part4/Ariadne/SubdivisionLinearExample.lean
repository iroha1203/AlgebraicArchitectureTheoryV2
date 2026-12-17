import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearCollapse
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapePermissionExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorIdentity
import Formal.SHIGURE.Part4.Ariadne.ScalarExample

/-! # A nonzero kernel vector for the column contraction in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]

variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable (L : Layout K) (h : e ∈ L.always)

/-- Every nonzero middle label yields a nonzero relative vector on
always allowed columns killed by contraction and by the face map. -/
theorem lost_column (z : F.Mid) (hz : z ≠ 0) :
    ∃ a : Demand.scope k (layout e L) F.selection ∅,
      a ≠ 0 ∧ F.contractEdges k lin L h a.val = 0 ∧
        Demand.D k (layout e L) F.selection (F.linear k lin) a = 0 := by
  let b := F.expand 0 z
  have hb : b ∈ (layout e L).C1 F.selection ∅ := by
    have ht := (F.scoped_edges L h ∅ b).mpr (by
      rw [show F.collapse b = 0 from F.collapse_expand 0 z]
      exact zero_mem _)
    simpa only [scope, Set.image_empty] using ht
  let a : Demand.scope k (layout e L) F.selection ∅ := ⟨⟨b,hb.1⟩,hb.2⟩
  have hc : F.contractEdges k lin L h a.val = 0 := Subtype.ext (F.collapse_expand 0 z)
  refine ⟨a, fun g => hz ?_, hc, ?_⟩
  · exact congrArg (fun y : Demand.scope k (layout e L) F.selection ∅ =>
      y.val.val (first e)) g
  · change Space.globalD1 k (F.linear k lin) (layout e L).P a.val = 0
    rw [F.contract_square k lin L h, hc, map_zero, map_zero]

end Factor

open Factor CellExample ReferenceExample

/-- On the second loop, the field element one gives a nonzero vector
in the kernel of the new always allowed block over every field. -/
theorem loop_column (k : Type o) [Field k] :
    let F := unitFactor (ReferenceExample.frame (1 : Multiplicative k)) (loop true)
    ∃ a : Demand.scope k (layout (loop true) sample) F.selection ∅,
      a ≠ 0 ∧ Demand.D k (layout (loop true) sample) F.selection
        (F.linear k (scalar_linear k)) a = 0 := by
  intro F
  let z : F.Mid := coordinate vertex (Multiplicative.ofAdd (1 : k))
  have hz : z ≠ 0 := by
    intro h
    have he := congrArg (scalarLabel k vertex) h
    rw [map_zero] at he
    exact one_ne_zero he
  obtain ⟨a,ha,_,hd⟩ := F.lost_column k (scalar_linear k) sample ((eligible true).mpr rfl) z hz
  exact ⟨a,ha,hd⟩

end SHIGURE.Ariadne.Subdivision
