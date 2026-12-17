import Formal.SHIGURE.Part4.Ariadne.StrictListBasis
import Formal.SHIGURE.Part4.Ariadne.AssemblyData

/-! # Obtaining the local lists of strict composition from finite bases -/

noncomputable section
namespace SHIGURE.Ariadne.StrictList
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (T : Chart k L H)
open Blocks Partition Module
variable [DecidableEq k] [Fintype k] {nx nz ny nb : ℕ}
  (b : Basis (Fin nx) k (Private k L T.O T.U R))
  (c : Basis (Fin ny) k (Space.C2 k L.P T.U R))
  (d : Basis (Fin nz) k (Public k L T.O T.U R))
  (v : Basis (Fin nb) k (Space.C0 k L.P T.U R))

/-- Step 5. Populate the product of object lists using only the two
support bases and the face coordinate rows of this chart. -/
def chartObjects : Fintype T.Obj :=
  basisObjects (actual k T.lin L T.O T.U H T.fixed) T.lift b c d

/-- Step 5. Populate each arrow list with all local labels, using the
actual section of the chart and the same internal elimination.
The supplied finite vertex basis enumerates the whole label space. -/
def chartArrows (p q : T.Obj) : Fintype (p ⟶ q) :=
  basisArrows (actual k T.lin L T.O T.U H T.fixed) T.lift b c d v p q

end SHIGURE.Ariadne.StrictList
