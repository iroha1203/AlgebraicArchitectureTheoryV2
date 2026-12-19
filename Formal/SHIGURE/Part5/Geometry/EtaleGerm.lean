import Formal.SHIGURE.Part5.Geometry.EtalePoint
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-!
# 補題D.1　近傍の座標と茎への射

## Implementation notes

小 site の対象をスライス圏へ忘れることで、幾何点の持ち上げを元のスキームへの射に戻す。茎は mathlib の点の余極限をそのまま使い、層化前の前層にも同じ射を使えるようにする。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)

/-- 補題D.1 の小 étale site の対象の基底上のスキーム。 -/
abbrev overBase (U : B.Etale) : Over B := (Scheme.Etale.forget B).obj U

/-- 補題D.1 の幾何点を通る持ち上げを与える基底上の射。 -/
def liftTo (U : B.Etale) (p : Spec (.of Ω) ⟶ (overBase U).left)
    (e : p ≫ (overBase U).hom = x) : (lifts x).obj U :=
  ⟨Over.homMk p e⟩

/-- 補題D.1 の持ち上げの元のスキームでの表示。 -/
def arrow {U : B.Etale} (y : (lifts x).obj U) : Spec (.of Ω) ⟶ (overBase U).left :=
  y.down.left

/-- 補題D.1 の持ち上げが指定した幾何点上にあること。 -/
theorem arrow_comp {U : B.Etale} (y : (lifts x).obj U) :
    arrow x y ≫ (overBase U).hom = x := Over.w y.down

/-- 補題D.1 の近傍の細分に沿った持ち上げの合成。 -/
theorem arrow_map {U V : B.Etale} (f : U ⟶ V) (y : (lifts x).obj U) :
    arrow x ((lifts x).map f y) = arrow x y ≫ ((Scheme.Etale.forget B).map f).left := rfl

/-- 補題D.1 の持ち上げの元の射を取り出す。 -/
theorem arrow_liftTo (U : B.Etale) (p : Spec (.of Ω) ⟶ (overBase U).left)
    (e : p ≫ (overBase U).hom = x) : arrow x (liftTo x U p e) = p := rfl

variable [IsSepClosed Ω] {Λ : Type*} [Ring Λ]

/-- 補題D.1 の幾何点における加群値前層の茎。 -/
abbrev stalk (F : B.Etaleᵒᵖ ⥤ ModuleCat.{u+1} Λ) :=
  (point x).presheafFiber.obj F

/-- 補題D.1 の幾何点を通る近傍の切断から茎への標準射。 -/
def germ (F : B.Etaleᵒᵖ ⥤ ModuleCat.{u+1} Λ) (U : B.Etale) (y : (lifts x).obj U) :
    F.obj (op U) ⟶ stalk x F := (point x).toPresheafFiber U y F

/-- 補題D.1 の芽は近傍から茎への余極限の構造射である。 -/
theorem germ_eq (F : B.Etaleᵒᵖ ⥤ ModuleCat.{u+1} Λ) (U : B.Etale) (y : (lifts x).obj U) :
    germ x F U y = (point x).toPresheafFiber U y F := rfl

/-- 補題D.1 の近傍を細分してから芽を取っても同じ結果を得る。 -/
theorem map_germ (F : B.Etaleᵒᵖ ⥤ ModuleCat.{u+1} Λ) {U V : B.Etale}
    (f : U ⟶ V) (y : (lifts x).obj U) :
    F.map f.op ≫ germ x F U y = germ x F V ((lifts x).map f y) :=
  (point x).toPresheafFiber_w f y F

end SHIGURE.SmallEtale
