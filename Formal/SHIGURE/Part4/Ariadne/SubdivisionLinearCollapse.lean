import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearTransport
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeDifferential
import Formal.SHIGURE.Part4.Ariadne.DemandMaps

/-! # Linear contraction on the free columns of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]

variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

include lin in
/-- The sum of the second segment and the transported first segment
is linear, and all the other entries are retained. -/
theorem collapse_smul (r : k) (a : F.selection.C1) :
    F.collapse (r • a) = r • F.collapse a := by
  funext d
  by_cases g : d = e
  · subst d
    rw [Pi.smul_apply, F.collapse_pair, F.collapse_pair, smul_add]
    exact congrArg (fun c => r • a (second e) + c) (F.right_smul k lin r (a (first e)))
  · let b : Rest e := ⟨d,g⟩
    exact (F.collapse_keep (r • a) b).trans
      (congrArg (fun x : R.A d.2.1 => r • x) (F.collapse_keep a b).symm)

variable (L : Layout K) (h : e ∈ L.always)

/-- Linear projection from new relative corrections to the old array. -/
def contractEdges : Space.G1 k (layout e L).P F.selection →ₗ[k] Space.G1 k L.P R where
  toFun a := ⟨F.collapse a.val, (F.fixed_edges L h a.val).mp a.property⟩
  map_add' a b := Subtype.ext (map_add F.collapse a.val b.val)
  map_smul' r a := Subtype.ext (F.collapse_smul k lin r a.val)

/-- Linear expansion of the face names used for the global equations. -/
def faceLine : Space.G2 k L.P R ≃ₗ[k] Space.G2 k (layout e L).P F.selection :=
  { F.faceScope L with
    map_smul' := by
      intro r a
      apply Subtype.ext
      funext f
      rcases f with f | f
      · rfl
      · exact Empty.elim f }

/-- The relative face equation agrees after contraction in degree one
and the induced linear identification in degree two. -/
theorem contract_square (a : Space.G1 k (layout e L).P F.selection) :
    Space.globalD1 k (F.linear k lin) (layout e L).P a =
      F.faceLine k L (Space.globalD1 k lin L.P (F.contractEdges k lin L h a)) :=
  Subtype.ext (F.collapse_d1 K a.val)

end Factor

end SHIGURE.Ariadne.Subdivision
