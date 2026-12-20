import Formal.SHIGURE.Part5.Transport.PartialTransport
import Formal.SHIGURE.Part5.Transport.ValueExamples

/-!
# 命題14.15　偶数上の値と変更後の部分操作系

## Implementation notes

同一視要求を等号に固定する。これなら恒等射が定理9.20 の修復を与えるので、
商の要求による失敗と値の降下自体の失敗を区別できる。
-/

open scoped TensorProduct
open CategoryTheory SHIGURE.QuotientsSymmetry
noncomputable section
namespace SHIGURE.LinearDomain
open MinimalRing.IntegerExample

/-- 命題14.15 の二例。係数を二元体に変更した後で、等号を要求する部分商まで
到達する値の組が包含の場合には存在し、半分を取る場合には存在しない。 -/
theorem even_repair_contrast :
    let U := LinearMap.range twice
    let S := ZMod 2
    let D := fun f : U →ₗ[ℤ] ℤ =>
      ∃ v : Unit → (U.baseChange S →ₗ[S] S ⊗[ℤ] ℤ),
        (∀ e x, v e ((U.subtype.baseChange S).rangeRestrict x) = f.baseChange S x) ∧
        Nonempty (PartialQuotientRepair
          (imageSystem S (fun _ => U) v (fun x => x)) Eq)
    D U.subtype ∧ ¬D halve.toLinearMap := by
  intro U S D
  constructor
  · obtain ⟨g,hg⟩ := even_inclusion_descends.exists
    exact ⟨fun _ => g, fun _ => hg, ⟨⟨_, 𝟙 _, Function.surjective_id, fun _ _ h => h⟩⟩⟩
  · rintro ⟨v,hv,_⟩
    exact halve_not_descends ⟨v (), hv ()⟩

end SHIGURE.LinearDomain
