import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapePermissionExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorIdentity
import Formal.SHIGURE.Part4.Ariadne.ScalarExample

/-! # When the new segment becomes visible in Theorem 11.12 -/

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
open Partition
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (L : Layout K) (h : e ∈ L.always) (O : Set (Edge V)) (U : Closed K)
  (out : e ∈ U.edges → e ∉ O)

/-- A nonzero parameter on a piece containing the edge is hidden
from an empty exterior but is read by one sharing that edge. -/
theorem visible_first (he : e ∈ U.edges) (b : F.Mid) (hb : b ≠ 0) :
    let t : F.parameter U := ⟨b, fun g => (g he).elim⟩
    let a := F.unfoldLocal L h U 0 t
    let d : (part e U).edges := ⟨first e, he⟩
    (split k (layout e L) ∅ (part e U) F.selection a).2.val.val d = 0 ∧
    (split k (layout e L) (project e ⁻¹' {e}) (part e U) F.selection a).2.val.val d ≠ 0 := by
  intro t a d
  constructor
  · exact mask_out k (layout e L) (part e U) F.selection
      (publicEdges (layout e L) ∅) a d (fun g => g.elim h.2 (fun u => u.2))
  · rw [shared_value _ _ _ _ _ _ _ (show d.val ∈ project e ⁻¹' {e} from rfl)]
    exact hb

open ReferenceExample CellExample

/-- The field element one supplies a visible first correction
on the subdivided second loop in the actual two-loop system. -/
theorem visible_loop (k : Type o) [Field k] :
    let e := loop true
    let F := unitFactor (ReferenceExample.frame (1 : Multiplicative k)) e
    let U := Closed.whole cells
    let d : (part e U).edges := ⟨first e, trivial⟩
    ∃ a : Space.C1 k (layout e sample).P (part e U) F.selection,
      (split k (layout e sample) ∅ (part e U) F.selection a).2.val.val d = 0 ∧
      (split k (layout e sample) (project e ⁻¹' {e}) (part e U) F.selection a).2.val.val d ≠ 0 := by
  intro e F U d
  let z : F.Mid := coordinate vertex (Multiplicative.ofAdd (1 : k))
  have hz : z ≠ 0 := by
    intro h
    have he := congrArg (scalarLabel k vertex) h
    rw [map_zero] at he
    exact one_ne_zero he
  exact ⟨_, F.visible_first k sample ((eligible true).mpr rfl) U trivial z hz⟩

end Factor

end SHIGURE.Ariadne.Subdivision
