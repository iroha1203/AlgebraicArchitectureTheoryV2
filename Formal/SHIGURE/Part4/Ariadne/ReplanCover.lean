import Formal.SHIGURE.Part4.Ariadne.CollectGlobal
import Formal.SHIGURE.Part4.Ariadne.RecodeRestriction

/-! # Values for a new cover in Theorem 11.7, step 5 -/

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
  (cover : Closed.Covers (fun i => (C i).U))
  {J' : Type*} (C' : J' → Chart k L H)
  (out' : ∀ i j, j ≠ i → (C' j).U.edges ⊆ (C' i).O)
  (cov' : Closed.Covers (fun i => (C' i).U))
  (l : List J) (complete : ∀ i, i ∈ l)
open Recode
include complete

/-- Step 5. The finite search on the old cover supplies the correction
needed by coordinate at every edge of the new chart. This also applies
when the regions coincide and only the sections change. -/
theorem cover_edge [∀ i, DecidablePred (· ∈ (C i).U.edges)]
    (a : Glue C S) (j : J') (d : (C' j).U.edges) :
    let F := changeTo (charts C out cover S) (charts C' out' cov' S)
    Collect.read (A := fun e : Edge V => R.A e.2.1) (fun i => (C i).U.edges)
      (fun i => ((C i).get.obj (a.point i)).solve.h.val) d.val l =
      some (((C' j).get.obj ((F.obj a).point j)).solve.h.val d) := by
  intro F
  rw [Collect.global_edge C out cover l complete]
  exact congrArg some (Unify.correction (C' j) ((Unify.recover C out cover S).obj a) d).symm

/-- Step 5. The same search at each vertex of the new cover gives
the original labels without a change of section on arrows. -/
theorem cover_vertex [∀ i, DecidablePred (· ∈ (C i).U.vertices)]
    {a b : Glue C S} (f : a ⟶ b) (j : J') (x : (C' j).U.vertices) :
    let F := changeTo (charts C out cover S) (charts C' out' cov' S)
    Collect.read (A := R.A) (fun i => (C i).U.vertices) (fun i => (Fiber.label (f.part i)).val)
      x.val l = some ((Fiber.label ((F.map f).part j)).val x) :=
  Collect.global_vertex C out cover l complete f x.val

end SHIGURE.Ariadne.Replan
