import Formal.SHIGURE.Part4.Ariadne.ReplanCoordinate

/-! # Passing a complete lookup to the new chart in Theorem 11.7

## Implementation notes

Require coverage on the requested region and zero values at fixed
edges. These proof arguments are erased. Every returned entry comes
from the supplied lookup, without evaluating any inverse functor.
-/

namespace SHIGURE.Ariadne.Replan
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (T : Chart k L H)
open Blocks Partition
variable (v : ∀ d : T.U.edges, Option (R.A d.val.2.1))

/-- Step 5. Turn successful edge lookups on the new region into a
relative cochain. A failed search is never replaced by zero. -/
def input (ok : ∀ d, (v d).isSome) (fixed : ∀ d : T.U.edges, d.val ∈ L.P.edges → v d = some 0) :
    Space.C1 k L.P T.U R := by
  refine ⟨fun d => (v d).get (ok d), ?_⟩
  refine (Piece.mem_relative _ _ _).mpr fun d hd => ?_
  exact Option.some.inj ((Option.some_get (ok d)).trans (fixed d hd))

/-- Step 5. The same proof applies to cover_edge, parent_edge and
the direct lookup of separate_edge. It supplies both preconditions
for input from equality on the requested names. -/
theorem ready (a : T.Obj) (h : ∀ d, v d = some ((T.get.obj a).solve.h.val d)) :
    (∀ d, (v d).isSome) ∧ (∀ d : T.U.edges, d.val ∈ L.P.edges → v d = some 0) := by
  refine ⟨fun d => by rw [h]; rfl, fun d hd => ?_⟩
  rw [h]
  exact congrArg some ((Piece.mem_relative _ _ _).mp (T.get.obj a).solve.h.property d hd)

variable [DecidablePred (· ∈ L.always)] [DecidablePred (· ∈ L.candidates)]
  [DecidablePred (· ∈ T.O)] (zero : ∀ x, R.A x) (hz : ∀ x, zero x = 0)
  (M : Space.C2 k L.P T.U R →ₗ[k] Private k L T.O T.U R)
  (ext : ∀ y : LinearMap.range (actual k T.lin L T.O T.U H T.fixed).D, M y.val = T.lift.lift y)

include ext in
/-- Theorem 11.7, step 5. Reading the values, splitting supports and
encoding with the new section computes the new pair at every point. -/
theorem from_read (a : T.Obj) (h : ∀ d, v d = some ((T.get.obj a).solve.h.val d)) :
    let A := actual k T.lin L T.O T.U H T.fixed
    let t := input T v (ready T v a h).1 (ready T v a h).2
    Effective.encode A M (divide T.U T.O zero hz t) = Effective.pair A a.point := by
  intro A t
  exact coordinate T zero hz M ext a t fun d =>
    Option.some.inj ((Option.some_get ((ready T v a h).1 d)).trans (h d))

end SHIGURE.Ariadne.Replan
