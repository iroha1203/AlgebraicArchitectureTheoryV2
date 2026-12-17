import Formal.SHIGURE.Part4.Ariadne.CollectData
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # Global outputs of the finite search in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Collect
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
  (l : List J) (complete : ∀ i, i ∈ l)
include complete

/-- Step 5. Read one correction after local decoding. Every list of
the cover indices gives the correction of (11.8) on the original name. -/
theorem global_edge [∀ i, DecidablePred (· ∈ (C i).U.edges)] (a : Glue C S) (d : Edge V) :
    read (A := fun e : Edge V => R.A e.2.1) (fun i => (C i).U.edges)
      (fun i => ((C i).get.obj (a.point i)).solve.h.val) d l =
      some (((Unify.recover C out cover S).obj a).coord d) := by
  obtain ⟨i, hi⟩ := cover.edges d
  refine read_eq _ _ _ _ _ ⟨i, complete i, hi⟩ ?_
  intro j hj
  have h := Unify.correction (C j) ((Unify.recover C out cover S).obj a) ⟨d, hj⟩
  rw [Unify.project_recover] at h
  exact h

/-- Step 5. Apply the same search to the unmodified local arrow
labels. Coverage of vertices also handles isolated vertices. -/
theorem global_vertex [∀ i, DecidablePred (· ∈ (C i).U.vertices)] {a b : Glue C S}
    (f : a ⟶ b) (x : V) :
    read (A := R.A) (fun i => (C i).U.vertices) (fun i => (Fiber.label (f.part i)).val)
      x l = some (((Unify.recover C out cover S).map f).vertex x) := by
  obtain ⟨i, hi⟩ := cover.vertices x
  exact read_eq _ _ _ _ _ ⟨i, complete i, hi⟩ fun j hj =>
    (Unify.recover_label C out cover f j ⟨x, hj⟩).symm

end SHIGURE.Ariadne.Collect
