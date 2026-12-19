import Formal.SHIGURE.Part5.Geometry.EtaleLocally
import Formal.SHIGURE.Part2.StackQuantities.PrimitiveTypes

/-!
# 補題D.1　第6章の分裂集合との比較

## Implementation notes

同じ宇宙の値域を使うとき、第6章のスライス圏上の前層を小 étale site に制限できる。
両方とも局所定数関数と前合成で定めているので、層化の選択を介さず前層の等式で比較する。
-/

open CategoryTheory AlgebraicGeometry
universe u
namespace SHIGURE.SmallEtale

/-- 補題D.1 の局所定数前層は定義6.9 の分裂集合の前層を小 étale site に制限したもの。
第6章で用いる集合と基底スキームの宇宙をそろえる。 -/
theorem locallyConstantPresheaf_eq_splitSetPresheaf (B : Scheme.{u}) (Λ : Type u) :
    locallyConstantPresheaf B Λ =
      (Scheme.Etale.forget B).op ⋙ StackQuantities.splitSetPresheaf B Λ := rfl

end SHIGURE.SmallEtale
