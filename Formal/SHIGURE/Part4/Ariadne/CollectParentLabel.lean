import Formal.SHIGURE.Part4.Ariadne.CollectData
import Formal.SHIGURE.Part4.Ariadne.ReassembleCoordinates
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # Finite recovery of intermediate vertex labels in Theorem 11.7

Restricting the assembled comparison to a child recovers its original
label. Evaluating the functor equality at one vertex avoids transporting
the endpoints of that comparison.
-/

namespace SHIGURE.Ariadne.Collect
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  {S : Set L.Candidate}
variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (D : Chart k L H) (hc : Closed.union (fun i => (C i).U) = D.U)

/-- Theorem 11.7, step 5. For the closed union and shared edges of
step 4, a complete list of children and decidable vertex membership
let `read` recover the label of `Reassemble.assemble` in any order,
including at isolated vertices. -/
theorem parent_vertex (l : List J) (complete : ∀ i, i ∈ l)
    [inst : ∀ i, DecidablePred (· ∈ (C i).U.vertices)] {a b : Glue C S}
    (f : a ⟶ b) (x : D.U.vertices) :
    @read V J R.A (fun i => (C i).U.vertices) inst
      (fun i => (Fiber.label (f.part i)).val) x.val l =
      some ((Fiber.label (((Reassemble.assemble C outside D hc S).map f).hom)).val x) := by
  obtain ⟨i, hi⟩ := Regional.vertex _ hc x
  rw [Reassemble.assembled_label C outside D hc f]
  refine @read_eq V J R.A (fun i => (C i).U.vertices) inst
    (fun i => (Fiber.label (f.part i)).val) x.val l _ ⟨i, complete i, hi⟩ ?_
  intro j hj
  exact congrArg (fun F : Glue C S ⥤ Glue C S =>
    (Fiber.label ((F.map f).part j)).val ⟨x.val, hj⟩)
    (Reassemble.familyCoding C outside hc S).get_put.symm

end SHIGURE.Ariadne.Collect
