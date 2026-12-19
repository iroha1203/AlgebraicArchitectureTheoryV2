import Formal.SHIGURE.Part5.Transport.ViewFunctor
import Formal.SHIGURE.Part1.LensCoordinates

/-!
# 例14.7　直積 lens と除外された状態

## Implementation notes

補助状態の型には非空性を課さない。読み取った view が埋め込みの像に
入ることを、制限後の状態を含める写像の像に属することと同定する。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.View

variable {V W : Type u} (j : W ↪ V) (C : Type u)

/-- 直積 lens を第2章の固定 view のファイバーで読む。 -/
def product (V C : Type u) : Lens.Fixed V := ⟨Lens.product V C,rfl⟩

/-- 制限後の状態は小さい view と補助状態の直積。 -/
def productEquiv : ((restriction j).obj (product V C)).val.State ≃ W × C where
  toFun s := (get j (product V C) s,s.val.2)
  invFun p := ⟨(j p.1,p.2),p.1,rfl⟩
  left_inv s := Subtype.ext (Prod.ext (get_spec j (product V C) s) rfl)
  right_inv p := Prod.ext (j.injective (get_spec j (product V C) ⟨(j p.1,p.2),p.1,rfl⟩)) rfl

/-- 直積表示では読み取りが第一射影になる。 -/
theorem product_get (s : States j (product V C)) :
    (productEquiv j C s).1 = ((restriction j).obj (product V C)).val.get s := rfl

/-- 直積表示では更新が第一成分だけを書き換える。 -/
theorem product_put (s : States j (product V C)) (w : W) :
    productEquiv j C (((restriction j).obj (product V C)).val.put s w) =
      (w,(productEquiv j C s).2) :=
  Prod.ext (get_put j (product V C) s w) rfl

/-- 直積の状態を元の状態に含める写像。 -/
def inclusion : ((restriction j).obj (product V C)).val.State → V × C := Subtype.val

/-- 含める写像は view 成分にだけ埋め込みを適用する。 -/
theorem inclusion_symm (p : W × C) :
    inclusion j C ((productEquiv j C).symm p) = (j p.1,p.2) := rfl

/-- 二点のうち 0 だけを残す。 -/
def zero : Unit ↪ Bool := ⟨fun _ => false, fun _ _ _ => Subsingleton.elim _ _⟩

/-- 0 に属する任意の状態は制限された関手の値に残る。 -/
theorem retained {C : Type} (c : C) :
    (false,c) ∈ Set.range (inclusion zero C) :=
  ⟨(productEquiv zero C).symm ((),c),rfl⟩

/-- 1 に属する状態は制限された関手の値に含まれない。 -/
theorem removed {C : Type} (c : C) :
    (true,c) ∉ Set.range (inclusion zero C) := by
  rintro ⟨s,h⟩
  have e : false = true :=
    (get_spec zero (product Bool C) s).trans (congrArg Prod.fst h)
  cases e

/-- 単元を補助状態とすると両方の view を実際に検査できる。 -/
theorem two_views :
    (false,()) ∈ Set.range (inclusion zero Unit) ∧
    (true,()) ∉ Set.range (inclusion zero Unit) := ⟨retained (),removed ()⟩

end SHIGURE.Transport.View
