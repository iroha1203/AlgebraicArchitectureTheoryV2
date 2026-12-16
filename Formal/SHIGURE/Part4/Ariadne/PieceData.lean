import Formal.SHIGURE.Part4.Ariadne.PieceDifferential
import Formal.SHIGURE.Part4.Ariadne.AdjustmentFace
import Formal.SHIGURE.Part4.Ariadne.CellDiagramClosed

/-! # Products over a closed part in Construction 11.2

## Implementation notes

All coordinates use the original vertex groups and the same terminal
vertices. Subtype indices keep parallel edges distinct and permit the
use of nested restrictions without renaming any generator.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Closed
open Piece
variable {K : Cells V} (U : Closed K) (R : Selection p q X)

/-- The local group of vertex cochains. -/
abbrev C0 := Values R.A U.vertices

/-- The local group of edge cochains. -/
abbrev C1 := Values (fun e : Edge V => R.A e.2.1) U.edges

/-- The local group of face cochains. -/
abbrev C2 := Values (fun f : K.F => R.A (K.tgt f)) U.faces

/-- The local group on three-cells. -/
abbrev C3 := Values (fun g : K.G => R.A (K.finish g)) U.triples

/-- Restrict the vertex product. -/
abbrev cut0 : R.C0 →+ U.C0 R := cut _ U.vertices

/-- Restrict the edge product. -/
abbrev cut1 : R.C1 →+ U.C1 R := cut _ U.edges

/-- Restrict the face product. -/
abbrev cut2 : R.C2 K →+ U.C2 R := cut _ U.faces

/-- Restrict the three-cell product. -/
abbrev cut3 : R.C3 K →+ U.C3 R := cut _ U.triples

/-- The local vertex differential. -/
def d0 : U.C0 R →+ U.C1 R := localMap R.d0 U.vertices U.edges

/-- The local edge differential. -/
def d1 : U.C1 R →+ U.C2 R := localMap (R.d1 K) U.edges U.faces

/-- The local face differential. -/
def d2 : U.C2 R →+ U.C3 R := localMap (R.d2 K) U.faces U.triples

end Closed
end SHIGURE.Ariadne
