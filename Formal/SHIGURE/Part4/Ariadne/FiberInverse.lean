import Formal.SHIGURE.Part4.Ariadne.FiberFunctor

/-! # Strict recovery on one member of the cover in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Fiber
open Blocks
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)
  (L : Layout K) (O : Set (Edge V)) (U : Closed K) (H : Frame K R) (e : L.P.Fixed H)
  (s : Blocks.Section (k := k) (X := Partition.Private k L O U R) (V := Space.C2 k L.P U R)
    (actual k lin L O U H e).D)

/-- Rewriting a local repair contributes no vertex displacement. -/
theorem vertex_eqToHom {P : Closed K} {A C : LocalRepair H P U} (h : A = C) :
    LocalReident.vertex (eqToHom h) = 0 := by
  cases h
  rfl

/-- Recovery returns every actual operation and every actual comparison. -/
theorem forward_backward :
    forward k lin L O U H e s ⋙ backward k lin L O U H e s = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun A => (encode k lin L O U H e s).left_inv A) ?_
  intro A C f
  apply vertex_ext U H
  rw [LocalReident.vertex_comp, LocalReident.vertex_comp, vertex_eqToHom, vertex_eqToHom,
    zero_add, add_zero]
  rfl

/-- The other composite returns both coordinates and the original vertex label. -/
theorem backward_forward :
    backward k lin L O U H e s ⋙ forward k lin L O U H e s = 𝟭 _ := by
  refine CategoryTheory.Functor.ext
    (fun p => Object.ext ((encode k lin L O U H e s).right_inv p.point)) ?_
  intro p q f
  apply hom_ext
  rw [label_comp, label_comp, label_eqToHom, label_eqToHom, zero_add, add_zero]
  rfl

end SHIGURE.Ariadne.Fiber
