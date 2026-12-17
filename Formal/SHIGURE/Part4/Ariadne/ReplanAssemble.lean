import Formal.SHIGURE.Part4.Ariadne.ReplanInput
import Formal.SHIGURE.Part4.Ariadne.CollectParentEdge

/-! # Local elimination at a node of the assembly tree in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Replan
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (C : J → Chart k L H)
  (out : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  {S : Set L.Candidate}
  (T : Chart k L H) (hc : Closed.union (fun i => (C i).U) = T.U)
  (l : List J) (complete : ∀ i, i ∈ l)
  [∀ i, DecidablePred (· ∈ (C i).U.edges)]
open Blocks Partition
variable [DecidablePred (· ∈ L.always)] [DecidablePred (· ∈ L.candidates)]
  [DecidablePred (· ∈ T.O)] (zero : ∀ x, R.A x) (hz : ∀ x, zero x = 0)
  (M : Space.C2 k L.P T.U R →ₗ[k] Private k L T.O T.U R)
  (ext : ∀ y : LinearMap.range (actual k T.lin L T.O T.U H T.fixed).D, M y.val = T.lift.lift y)

include ext in
/-- Theorem 11.7, step 5. Compute the new public and internal
coordinates at an assembly node, using the extension of the new
section and the same finite search on the children as for labels. -/
theorem assemble (a : Glue C S) :
    let b := ((Reassemble.assemble C out T hc S).obj a).obj
    let A := actual k T.lin L T.O T.U H T.fixed
    let v := fun d : T.U.edges =>
      Collect.read (A := fun e : Edge V => R.A e.2.1) (fun i => (C i).U.edges)
        (fun i => ((C i).get.obj (a.point i)).solve.h.val) d.val l
    let h := ready T v b (Collect.parent_edge C out T hc l complete a)
    Effective.encode A M (divide T.U T.O zero hz (input T v h.1 h.2)) =
      Effective.pair A b.point := by
  intro b A v h
  exact from_read T v zero hz M ext b (Collect.parent_edge C out T hc l complete a)

end SHIGURE.Ariadne.Replan
