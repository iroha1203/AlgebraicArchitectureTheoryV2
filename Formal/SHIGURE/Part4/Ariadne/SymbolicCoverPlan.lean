import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverValues
import Formal.SHIGURE.Part4.Ariadne.UnifyNatural
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # Fixed local inputs for a symbolic cover in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber Assembly CategoryTheory Quiver
universe l o u v w t i j m n s r y
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  {P : Type y} [AddCommGroup P] [Module k P]

/-- Store the block maps and affine right hand side before any
choice of value. The two edge spaces and the face and vertex spaces
use the same supports as the actual local chart. -/
structure Plan (k : Type o) [Field k] (L : Layout K) (R : Selection p q X)
    [∀ x, Module k (R.A x)] (P : Type y) [AddCommGroup P] [Module k P] where
  /-- Closed member of the cover. -/
  U : Closed K
  /-- All other occurrences of edge names. -/
  O : Set (Edge V)
  /-- Constant block maps with their affine constant. -/
  sys : System k (Partition.Private k L O U R) (Partition.Public k L O U R)
    (Space.C2 k L.P U R) (Space.C0 k L.P U R)
  /-- Linear part of the right hand side. -/
  par : P →ₗ[k] Space.C2 k L.P U R
  /-- The section is chosen once, before any evaluation. -/
  lift : Blocks.Section (k := k) (X := Partition.Private k L O U R)
    (V := Space.C2 k L.P U R) sys.D

namespace Plan
variable (C : Plan k L R P) (v : P)

/-- The complete local fiber, including the internal kernel. -/
abbrev Obj := Layer C.sys C.par C.lift v

/-- Read an edge directly from the generated public coordinates. -/
def value (a : C.Obj v) (d : C.U.edges) : R.A d.val.2.1 :=
  a.obj.point.1.val.1.val.val d

/-- The vertex corrections of the original local reidentifications. -/
def vertex {a b : C.Obj v} (f : a ⟶ b) : Space.C0 k L.P C.U R := label f.hom

end Plan

end SHIGURE.Ariadne.Symbolic
