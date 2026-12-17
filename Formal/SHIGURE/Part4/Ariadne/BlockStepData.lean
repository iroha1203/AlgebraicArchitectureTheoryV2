import Formal.SHIGURE.Part4.Ariadne.ReassembleData

/-! # Selecting the children of one assembly step in Theorem 11.7

## Implementation notes

Project to a subfamily indexed by a map. The new family keeps the original
charts with their external occurrences. It is only when assembling the
parent that the public support can shrink.
-/

noncomputable section
namespace SHIGURE.Ariadne.BlockStep
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Recode
variable {W : Closed K} {S T : Set L.Candidate}
open Reassemble Unify
variable (C : J → Chart k L H) (S : Set L.Candidate)

/-- Select a single member as a permitted point, retaining the local morphism. -/
def member (i : J) : Glue C S ⥤ (C i).Scoped S where
  obj a := ⟨a.point i, a.allowed i⟩
  map f := ObjectProperty.homMk (f.part i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Select and reindex any subfamily of the current representation. -/
def select {I : Type*} (r : I → J) : Glue C S ⥤ Glue (fun i => C (r i)) S where
  obj a :=
    { point := fun i => a.point (r i)
      allowed := fun i => a.allowed (r i)
      agree := fun i j => a.agree (r i) (r j) }
  map f :=
    { part := fun i => f.part (r i)
      agree := fun i j => f.agree (r i) (r j) }
  map_id _ := Assembly.Arrow.ext fun _ => rfl
  map_comp _ _ := Assembly.Arrow.ext fun _ => rfl

/-- A functor into a strict family is determined by its objects and all
its original vertex labels. -/
theorem detect {M : Type*} [Category M] {F G : M ⥤ Glue C S}
    (ho : ∀ a, F.obj a = G.obj a)
    (ha : ∀ a b (f : a ⟶ b) (i : J), label ((F.map f).part i) = label ((G.map f).part i)) :
    F = G := by
  refine CategoryTheory.Functor.ext ho ?_
  intro a b f
  apply Assembly.Arrow.ext
  intro i
  apply Fiber.hom_ext
  rw [Assembly.Arrow.comp_part, Assembly.Arrow.comp_part, label_comp, label_comp,
    transport_label, transport_label, zero_add, add_zero]
  exact ha a b f i

end SHIGURE.Ariadne.BlockStep
