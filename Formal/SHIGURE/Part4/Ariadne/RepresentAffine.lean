import Formal.SHIGURE.Part4.Ariadne.RepresentReference
import Formal.SHIGURE.Part4.Ariadne.CollectGlobal

/-! # Passing from the finite search to shifted coordinates in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Represent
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
  (cover : Closed.Covers (fun i => (C i).U)) (a : R.C1)
  (l : List J) (complete : ∀ i, i ∈ l)
open Recode
include complete

/-- Step 5. Subtract the shift from the finite lookup at each
original edge, without testing the shifted value for zero. -/
theorem to_reference [∀ i, DecidablePred (· ∈ (C i).U.edges)] (t : Glue C S) (d : Edge V) :
    let F := changeTo (charts C out cover S) (reference H L S a)
    (Collect.read (A := fun e : Edge V => R.A e.2.1) (fun i => (C i).U.edges)
      (fun i => ((C i).get.obj (t.point i)).solve.h.val) d l).map (· - a d) =
      some ((F.obj t).h d) := by
  intro F
  rw [Collect.global_edge C out cover l complete]
  rfl

/-- Step 5. The same search without any shift computes the
comparison on vertices at the new reference. -/
theorem to_reference_label [∀ i, DecidablePred (· ∈ (C i).U.vertices)]
    {t u : Glue C S} (f : t ⟶ u) (x : V) :
    let F := changeTo (charts C out cover S) (reference H L S a)
    Collect.read (A := R.A) (fun i => (C i).U.vertices) (fun i => (Fiber.label (f.part i)).val)
      x l = some ((F.map f).b.val x) :=
  Collect.global_vertex C out cover l complete f x

end SHIGURE.Ariadne.Represent
