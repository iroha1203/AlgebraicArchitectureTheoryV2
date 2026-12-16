import Formal.SHIGURE.Part4.Ariadne.SectionsData
import Formal.SHIGURE.Part4.Ariadne.CellDiagramOverlap
import Formal.SHIGURE.Part4.Ariadne.ScopeNative

/-! # Relative cochains on a closed piece in Theorem 11.6

## Implementation notes

Keep the cell names of the ambient presentation. Each group is
the actual kernel of restriction to the closed intersection, so
the existing locality lemmas also prove that its differential lands
in the next kernel.
-/

noncomputable section
namespace SHIGURE.Ariadne.LocalKernel
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} (P U : Closed K) (R : Selection p q X)

/-- Cochains on vertices vanishing on the prescribed part. -/
abbrev C0 := Relative R.A P.vertices U.vertices

/-- Global restriction to the retained vertices. -/
abbrev cut0 : P.rel0 R →+ C0 P U R :=
  project R.A P.vertices U.vertices

/-- Cochains on edges vanishing on the prescribed part. -/
abbrev C1 := Relative (fun e : Edge V => R.A e.2.1) P.edges U.edges

/-- Global restriction to the retained edges. -/
abbrev cut1 : P.rel1 R →+ C1 P U R :=
  project (fun e : Edge V => R.A e.2.1) P.edges U.edges

/-- Cochains on faces vanishing on the prescribed part. -/
abbrev C2 := Relative (fun f : K.F => R.A (K.tgt f)) P.faces U.faces

/-- Global restriction to the retained faces. -/
abbrev cut2 : P.rel2 R →+ C2 P U R :=
  project (fun f : K.F => R.A (K.tgt f)) P.faces U.faces

/-- Cochains on triples vanishing on the prescribed part. -/
abbrev C3 := Relative (fun g : K.G => R.A (K.finish g)) P.triples U.triples

/-- Global restriction to the retained triples. -/
abbrev cut3 : P.rel3 R →+ C3 P U R :=
  project (fun g : K.G => R.A (K.finish g)) P.triples U.triples

/-- The differential on relative vertices in the piece. -/
def d0 : C0 P U R →+ C1 P U R where
  toFun a := ⟨U.d0 R a.val, by
    let h := P.inter_right U
    change h.res1 R (U.d0 R a.val) = 0
    rw [← h.d0_res, show h.res0 R a.val = 0 from a.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (U.d0 R))
  map_add' a b := Subtype.ext (map_add (U.d0 R) a.val b.val)

/-- The differential on relative edges in the piece. -/
def d1 : C1 P U R →+ C2 P U R where
  toFun a := ⟨U.d1 R a.val, by
    let h := P.inter_right U
    change h.res2 R (U.d1 R a.val) = 0
    rw [← h.d1_res, show h.res1 R a.val = 0 from a.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (U.d1 R))
  map_add' a b := Subtype.ext (map_add (U.d1 R) a.val b.val)

/-- The differential on relative faces in the piece. -/
def d2 : C2 P U R →+ C3 P U R where
  toFun a := ⟨U.d2 R a.val, by
    let h := P.inter_right U
    change h.res3 R (U.d2 R a.val) = 0
    rw [← h.d2_res, show h.res2 R a.val = 0 from a.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (U.d2 R))
  map_add' a b := Subtype.ext (map_add (U.d2 R) a.val b.val)

end SHIGURE.Ariadne.LocalKernel
