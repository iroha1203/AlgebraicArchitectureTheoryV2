import Formal.SHIGURE.Part4.Ariadne.FiberInverse
import Formal.SHIGURE.Part4.Ariadne.BlocksFinite
import Formal.SHIGURE.Part4.Ariadne.PartitionRegion
import Formal.SHIGURE.Part4.Ariadne.PartitionValues

/-! # One local representation for all scopes in Theorem 11.7

## Implementation notes

Store the outside occurrences separately. For a child of an intermediate
region they can include edges used outside its parent. Neither the choice
of section nor the system of equations depends on the permission set.
-/

noncomputable section
namespace SHIGURE.Ariadne.Assembly
open Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}

/-- Input of (11.9) for a member or an assembled region. -/
structure Chart (k : Type o) [Field k] [∀ x, Module k (R.A x)] (L : Layout K) (H : Frame K R) where
  /-- Closed region. -/
  U : Closed K
  /-- Names appearing outside the region. -/
  O : Set (Edge V)
  /-- Edge transport is linear in the given field. -/
  lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b
  /-- Fixed faces already satisfy their laws. -/
  fixed : L.P.Fixed H
  /-- Chosen lift of the internal image. -/
  lift : Blocks.Section (k := k) (X := Partition.Private k L O U R) (V := Space.C2 k L.P U R)
    (actual k lin L O U H fixed).D

namespace Chart
variable (C : Chart k L H)

/-- The local action groupoid includes every private kernel coordinate. -/
abbrev Obj := Model k C.lin L C.O C.U H C.fixed C.lift

/-- Read the public cochain on any edge of the region. -/
def value (p : C.Obj) (d : C.U.edges) : R.A d.val.2.1 :=
  p.point.1.val.val.val d

/-- The full permission test is performed on the public cochain alone. -/
def Allowed (S : Set L.Candidate) (p : C.Obj) : Prop :=
  ∀ (d : L.Candidate) (h : d.val ∈ C.U.edges), d ∉ S → C.value p ⟨d.val, h⟩ = 0

/-- Actual operations to local coordinates. -/
def put : LocalRepair H L.P C.U ⥤ C.Obj :=
  forward k C.lin L C.O C.U H C.fixed C.lift

/-- Local coordinates to actual operations. -/
def get : C.Obj ⥤ LocalRepair H L.P C.U :=
  backward k C.lin L C.O C.U H C.fixed C.lift

end Chart
end SHIGURE.Ariadne.Assembly
