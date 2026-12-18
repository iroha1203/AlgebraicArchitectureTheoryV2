import Formal.SHIGURE.Part4.Ariadne.LocalKernelRestriction

/-! # The sequence of closed subpresentations in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Quiver Ariadne Ariadne.LocalKernel
universe i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}

/-- The cells of a closed piece retain their ambient names and the
original paths and faces. No finite bound on the number of cells is used. -/
structure Cover (K : Cells.{u,v,s,r} V) where
  /-- Increasing closed pieces. -/
  part : ℕ → Closed K
  /-- Inclusions are given on the four sorts of cells. -/
  inc {a b : ℕ} : a ≤ b → (part a).Sub (part b)
  /-- Every vertex occurs. -/
  vertices : ∀ v, ∃ a, v ∈ (part a).vertices
  /-- Every edge occurs. -/
  edges : ∀ e, ∃ a, e ∈ (part a).edges
  /-- Every face occurs. -/
  faces : ∀ f, ∃ a, f ∈ (part a).faces
  /-- Every three-cell occurs. -/
  triples : ∀ g, ∃ a, g ∈ (part a).triples

variable (c : Cover K) (P : Closed K) (H : Frame K R)

/-- The relative complexes with the same transport and fixed cells. -/
abbrev stage (a : ℕ) := complex P (c.part a) H

/-- Adjacent restriction is a map of cochain complexes. -/
def next (a : ℕ) : stage c P H (a+1) ⟶ stage c P H a :=
  restriction P H (c.inc (Nat.le_succ a))

/-- The projection of the original relative complex. -/
def atStage (a : ℕ) : P.relative H ⟶ stage c P H a :=
  toPiece P (c.part a) H

/-- The components define a cone on the tower. -/
theorem adjacent (a : ℕ) : atStage c P H (a+1) ≫ next c P H a = atStage c P H a :=
  toPiece_comp P (c.inc (Nat.le_succ a)) H

/-- This is the commutation with the actual differentials of Chapter 11. -/
theorem commutes (a b d : ℕ) :
    (next c P H a).f b ≫ (stage c P H a).d b d =
      (stage c P H (a+1)).d b d ≫ (next c P H a).f d :=
  (next c P H a).comm b d

end SHIGURE.Exhaustion
