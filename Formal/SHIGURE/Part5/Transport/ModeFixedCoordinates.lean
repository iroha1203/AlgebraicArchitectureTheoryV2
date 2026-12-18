import Formal.SHIGURE.Part5.Transport.ModeFixed

/-!
# 構成14.4　固定した担体を保つ座標同型

## Implementation notes

固定係数に限った担体写像の恒等性を、テストに移る前の実現の同型に課す。
これを許可理論上の全体圏での恒等性に移して、標準再添字づけと合成する。
-/

open CategoryTheory Opposite
universe u v w j h c d
noncomputable section
namespace SHIGURE.Transport.Exact.Row

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} (D : Row r M)
  {C : Type c} [Category.{d} C] (G : Carrier M C) (N : C) {a b : J}

/-- 原始実現での固定条件を課した座標。 -/
structure FixedCoordinates (b : J) (A : M.obj (op b)) extends D.Coordinates b A where
  /-- 係数担体は変わらない。 -/
  carrier : (G.read b).obj A = (G.read b).obj obj
  /-- 実現の同型は係数担体の上では恒等。 -/
  identity : (G.read b).map iso.hom = eqToHom carrier

/-- 全体圏での単位比較を除けば恒等の座標同型。 -/
theorem vertical_identity {A : M.obj (op b)} (t : D.FixedCoordinates G b A) :
    G.total.map ((Pseudofunctor.CoGrothendieck.ι M.toPseudoFunctor' b).map t.iso.hom) =
      eqToHom t.carrier := by
  change G.action _ = _
  simp only [Carrier.action,Pseudofunctor.CoGrothendieck.ι,
    CategoryTheory.Functor.toPseudoFunctor'_mapId,eqToIso.inv,Cat.eqToHom_app,
    CategoryTheory.Functor.map_comp,eqToHom_map,t.identity,eqToHom_trans]

/-- 再添字づけ後に同じ係数担体の上で座標を変更する。 -/
def fixedChosen (e : a ≅ b) (t : ∀ X : (D.fixedProjection G N).Fiber a,
    D.FixedCoordinates G b (D.canonical X.val.val (eqToIso X.property ≪≫ e)).obj.fiber) :
    FiberLift (D.fixedProjection G N) e := by
  refine D.fixedFamily G e (fun X => D.coordinates X.val.val (eqToIso X.property ≪≫ e)
    (t X).toCoordinates) ?_
  intro X
  let h := eqToIso X.property ≪≫ e
  refine ⟨(G.same h.inv X.val.val.data.obj.fiber).symm.trans (t X).carrier,?_⟩
  change G.total.map ((D.canonical X.val.val h).iso.hom ≫
    (Pseudofunctor.CoGrothendieck.ι M.toPseudoFunctor' b).map (t X).iso.hom) = _
  rw [CategoryTheory.Functor.map_comp, D.canonical_fixed, D.vertical_identity,eqToHom_trans]

/-- 固定した担体の上の全ての射に対して標準射の前合成が全単射。 -/
theorem fixed_bijective (e : a ≅ b) (F : FiberLift (D.fixedProjection G N) e)
    (X : (D.fixedProjection G N).Fiber a) (Z : D.Fixed G N)
    (v : (D.fixedProjection G N).obj (F.obj X).val ⟶ (D.fixedProjection G N).obj Z) :
    Function.Bijective (Ariadne.precompLift (D.fixedProjection G N)
      (F.iso X).hom (Z := Z) v) :=
  (Ariadne.strong_iff _ _).mp (Ariadne.Strong.iso _ _) Z v

end SHIGURE.Transport.Exact.Row
