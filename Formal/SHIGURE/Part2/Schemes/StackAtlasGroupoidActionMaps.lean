import Formal.SHIGURE.Part2.Schemes.StackAtlasGroupoid
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleMaps
import Formal.SHIGURE.Part2.Schemes.StackModuleAtlasAction

/-! # Equivariance on the original atlas relation

For two arbitrary atlas actions, a single equivariance square on the actual
represented relation determines equivariance on every scheme test.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open StackGeometry.AtlasGroupoid
open scoped Pseudofunctor.StrongTrans
universe u
/-- The pseudofunctor of quasi-coherent scheme modules supplies the coefficient fibers and their pullbacks. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

namespace StackAtlasGroupoidAction

/-- Pulling an equivariance square back along a relation test gives the square between the corresponding pulled coefficient maps. -/
private theorem pullback_equivariance {P : StackGeometry.SchemePF.{u}}
    {X G Y : Scheme.{u}} (M N : P.obj (.mk (op X))) (i : M ⟶ N)
    (s t : G ⟶ X)
    (φ : (P.map s.op.toLoc).toFunctor.obj M ⟶ (P.map t.op.toLoc).toFunctor.obj M)
    (ψ : (P.map s.op.toLoc).toFunctor.obj N ⟶ (P.map t.op.toLoc).toFunctor.obj N)
    (sq : (P.map s.op.toLoc).toFunctor.map i ≫ ψ =
      φ ≫ (P.map t.op.toLoc).toFunctor.map i)
    (g : Y ⟶ G) (a b : Y ⟶ X) (ha : g ≫ s = a) (hb : g ≫ t = b) :
    (P.map a.op.toLoc).toFunctor.map i ≫ pullHom ψ g a b ha hb =
      pullHom φ g a b ha hb ≫ (P.map b.op.toLoc).toFunctor.map i := by
  let A := Cat.Hom.toNatIso (P.mapComp' s.op.toLoc g.op.toLoc a.op.toLoc
    (congrArg (fun k => k.op.toLoc) ha))
  let B := Cat.Hom.toNatIso (P.mapComp' t.op.toLoc g.op.toLoc b.op.toLoc
    (congrArg (fun k => k.op.toLoc) hb))
  have hp := congrArg (fun k => (P.map g.op.toLoc).toFunctor.map k) sq
  simp only [CategoryTheory.Functor.map_comp] at hp
  have h := conjugated_square (A.app N) (B.app N) (A.app M) (B.app M)
    ((P.map a.op.toLoc).toFunctor.map i) ((P.map b.op.toLoc).toFunctor.map i)
    ((P.map g.op.toLoc).toFunctor.map ((P.map s.op.toLoc).toFunctor.map i))
    ((P.map g.op.toLoc).toFunctor.map ((P.map t.op.toLoc).toFunctor.map i))
    ((P.map g.op.toLoc).toFunctor.map ψ) ((P.map g.op.toLoc).toFunctor.map φ)
    (A.hom.naturality i) (B.hom.naturality i) hp.symm
  exact h.symm


variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}} {x : StackGeometry.Fiber F X}
    (R : Representation F x) (A B : StackAtlasModuleAction F x) (m : A.module ⟶ B.module)
    (hm : (Q.map (source R).op.toLoc).toFunctor.map m ≫
        B.hom (source R) (target R) (universalIso R).hom =
      A.hom (source R) (target R) (universalIso R).hom ≫
        (Q.map (target R).op.toLoc).toFunctor.map m)

/-- Transports the equivariance square of an atlas action map to a test scheme along the specified
structural arrow. -/
private theorem equivariance_on_pullback {U Y : Scheme.{u}}
    (a b : U ⟶ X) (φ : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x)
    (square : (Q.map a.op.toLoc).toFunctor.map m ≫ B.hom a b φ =
      A.hom a b φ ≫ (Q.map b.op.toLoc).toFunctor.map m)
    (g : Y ⟶ U) (l r : Y ⟶ X) (hl : g ≫ a = l) (hr : g ≫ b = r)
    (ψ : (F.map l.op.toLoc).toFunctor.obj x ⟶ (F.map r.op.toLoc).toFunctor.obj x)
    (hψ : pullHom φ g l r hl hr = ψ) :
    (Q.map l.op.toLoc).toFunctor.map m ≫ B.hom l r ψ =
      A.hom l r ψ ≫ (Q.map r.op.toLoc).toFunctor.map m := by
  have h := pullback_equivariance (P := Q) A.module B.module m a b
    (A.hom a b φ) (B.hom a b φ) square g l r hl hr
  simpa only [A.pullHom_hom, B.pullHom_hom, hψ] using h

include R hm

/-- Pulling the single original relation square back along the actual
classifier gives equivariance on each original invertible arrow. -/
theorem groupoid_equivariance_iso {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x) :
    (Q.map a.op.toLoc).toFunctor.map m ≫ B.hom a b α.hom =
      A.hom a b α.hom ≫ (Q.map b.op.toLoc).toFunctor.map m := by
  exact equivariance_on_pullback A B m (source R) (target R) (universalIso R).hom hm
    (classify R a b α) a b (classify_source R a b α) (classify_target R a b α) α.hom
    (classify_arrow R a b α)

/-- Original groupoid equivariance yields a morphism of arbitrary atlas
actions. All testwise squares are derived from their actual classifiers. -/
def homOfGroupoidEquivariant (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y)) :
    StackAtlasModuleAction.Hom A B where
  hom := m
  comm {Y} a b α := by
    letI := hF Y
    exact groupoid_equivariance_iso (F := F) (x := x) R A B m hm a b (asIso α)

/-- The generated action morphism retains the original map on the atlas. -/
theorem homOfGroupoidEquivariant_hom (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y)) :
    (homOfGroupoidEquivariant R A B m hm hF).hom = m := rfl

end StackAtlasGroupoidAction
end SHIGURE.SchemeDescent
