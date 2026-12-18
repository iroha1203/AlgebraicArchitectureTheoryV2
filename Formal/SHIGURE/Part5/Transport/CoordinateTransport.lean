import Formal.SHIGURE.Part5.Transport.CoordinateChart

/-!
# 構成14.4・定理14.5　各座標を同じ射影で比較する

## Implementation notes

標準再添字づけの対象を取り出して各方式の担体の指定に使う。
対象の選択は順逆で別々であるため、単位・余単位の比較も両方向に
選んだ座標の標準射から得られる同じ自然同型で書く。
-/

open CategoryTheory Opposite
universe u v w j h c d
noncomputable section
namespace SHIGURE.Transport.Exact.Row

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} (D : Row r M)
  {C : Type c} [Category.{d} C] (G : Carrier M C) (N : C) {a b : J} (e : a ≅ b)

/-- 逆の名前による標準表示の実際のモデル。 -/
abbrev renamed (X : (D.fixedProjection G N).Fiber a) : M.obj (op b) :=
  (D.canonical X.val.val (eqToIso X.property ≪≫ e)).obj.fiber

variable (t : D.Changes G N e) (z : D.Changes G N e.symm)

/-- 標準座標と選び直した座標の随伴単位は標準表示との比較を介して一致する。 -/
theorem compare_unit (X : (D.fixedProjection G N).Fiber a) :
    (D.fixedTransport G N e).unit.app X ≫
      (D.comparison G N e.symm z).hom.app ((D.fixedTransport G N e).functor.obj X) ≫
      (D.equivalence G N e t z).inverse.map ((D.comparison G N e t).hom.app X) =
      (D.equivalence G N e t z).unit.app X :=
  FiberLift.unit_compare (D.fixedStandard G N e) (D.fixedChosen G N e t)
    (D.fixedStandard G N e.symm) (D.fixedChosen G N e.symm z) X

/-- 余単位も同じ二つの自然同型で比較される。 -/
theorem compare_counit (Y : (D.fixedProjection G N).Fiber b) :
    (D.comparison G N e t).hom.app ((D.fixedTransport G N e).inverse.obj Y) ≫
      (D.equivalence G N e t z).functor.map ((D.comparison G N e.symm z).hom.app Y) ≫
      (D.equivalence G N e t z).counit.app Y =
      (D.fixedTransport G N e).counit.app Y :=
  FiberLift.counit_compare (D.fixedStandard G N e) (D.fixedChosen G N e t)
    (D.fixedStandard G N e.symm) (D.fixedChosen G N e.symm z) Y

/-- 各対象の座標変更で得た標準射は任意の後続射に対し一意的な因子を与える。 -/
theorem chosen_bijective (X : (D.fixedProjection G N).Fiber a) (Z : D.Fixed G N)
    (v : (D.fixedProjection G N).obj ((D.fixedChosen G N e t).obj X).val ⟶
      (D.fixedProjection G N).obj Z) :
    Function.Bijective (Ariadne.precompLift (D.fixedProjection G N)
      ((D.fixedChosen G N e t).iso X).hom (Z := Z) v) :=
  D.fixed_bijective G N e (D.fixedChosen G N e t) X Z v

end SHIGURE.Transport.Exact.Row
