import Formal.SHIGURE.Part5.Transport.ConstraintTensorRaw
import Formal.SHIGURE.Part5.Transport.ReductFunctor

/-!
# 構成14.10c　多重線形性を検査する前の比較

## Implementation notes

追加された多重線形条件は翻訳代表の整合に影響しない。元の代表とその制限を使って、
許容性を仮定せずに比較の両方向の保存式を制限する。逆元欄は特殊化ごとに照合する。
-/

open CategoryTheory

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Tensor

open Restriction (Plan smaller)
open Intertwining

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] {D : Input k}

/-- 任意のテンソル表示での比較を元の配列と行列で読み直す。 -/
private theorem unwrap_matches {t : Terms D} (x y : Raw (input D) R)
    (f : Label (input D) R x.index y.index) :
    Matches (terms D t) x y f ↔
      Matches t ((rawEquiv D R).symm x) ((rawEquiv D R).symm y) (labels D f) :=
  matches_iff D t ((rawEquiv D R).symm x) ((rawEquiv D R).symm y) f

/-- 追加式の有無にかかわらず指定した代表の恒等比較は同じである。 -/
private theorem coherent_identity {t : Terms D} (h : Coherent t R) (x : Raw (input D) R) :
    Matches (terms D t) x x (Label.identity (input D) R x.index) := by
  rw [unwrap_matches]
  erw [labels_id D (R := R) x.index]
  exact Intertwining.identity h _

/-- 比較の両方向の保存式を元に戻し、指定した代表の積の整合を使う。 -/
private theorem coherent_product {t : Terms D} (h : Coherent t R) {x y z : Raw (input D) R}
    {f : Label (input D) R x.index y.index} {g : Label (input D) R y.index z.index}
    (p : Matches (terms D t) x y f) (q : Matches (terms D t) y z g) :
    Matches (terms D t) x z (f.trans g) := by
  rw [unwrap_matches, labels_trans]
  exact Intertwining.product h ((unwrap_matches x y f).mp p) ((unwrap_matches y z g).mp q)

/-- 元の生記録での比較の単位と積からテンソル表示での両法則を得る。 -/
theorem coherent {t : Terms D} (h : Coherent t R) : Coherent (terms D t) R :=
  coherent_iff.mpr ⟨coherent_identity h, fun p q => coherent_product h p q⟩

variable (C : Plan D)

/-- 制限前の全生記録の比較から、制限後の残る操作・量・辺・印の両方向の保存を得る。 -/
theorem structural {x y : Raw (input D) R} {f : Label (input D) R x.index y.index}
    (h : Matches (terms D (Reduct.original C)) x y f) :
    Matches (terms (smaller C) (Reduct.selected C)) (rawSelect C x) (rawSelect C y)
      (labelSelect C f) := by
  let e := (rawEquiv D R).symm
  exact (matches_iff (smaller C) (Reduct.selected C) (Restriction.rawSelect C (e x))
    (Restriction.rawSelect C (e y)) (labelSelect C f)).mpr
      (Reduct.structural C ((matches_iff D (Reduct.original C) (e x) (e y) f).mp h))

/-- 設定14.9(4) の構造比較を全て含む制限関手。 -/
def restrictAll (h : Coherent (Reduct.original C) R) (g : Coherent (Reduct.selected C) R) :
    letI := allGroupoid (coherent h)
    letI := allGroupoid (coherent g)
    Raw (input D) R ⥤ Raw (input (smaller C)) R := by
  letI := allGroupoid (coherent h)
  letI := allGroupoid (coherent g)
  exact {
    obj := rawSelect C
    map f := ⟨_,structural C f.property⟩
    map_id x := Subtype.ext (labelSelect_identity C x.index)
    map_comp f l := Subtype.ext (labelSelect_trans C f.val l.val) }

variable [Algebra k R] [Algebra k S]

/-- 多重線形性の方程式を追加しても逆元の判定は変わらない。 -/
theorem units_wrap (x : Raw D R) : units (wrap D x) ↔ units x := by
  change (∀ i, x.inverse i *
    MvPolynomial.aeval (packData x.data).coordinates ((D.spec x.index).unitValue i) = 1) ↔ _
  rw [pack_coordinates]
  exact Iff.rfl

/-- 元の宣言選択の支持により、任意の特殊化で逆元の正しさを保存・反映する。 -/
theorem units_select (x : Raw (input D) R) (b : R →ₐ[k] S) :
    units (rawMap (input (smaller C)) b (rawSelect C x)) ↔ units (rawMap (input D) b x) :=
  let y := (rawEquiv D R).symm x
  (units_wrap (rawMap (smaller C) b (Restriction.rawSelect C y))).trans
    ((Reduct.units_select C y b).trans (units_wrap (rawMap D b y)).symm)

end SHIGURE.Transport.Constraint.Tensor
