import Formal.SHIGURE.Part5.Transport.MateFreeAdj

/-!
# 例15.2a　混合正方形の二つの係数随伴

## Implementation notes

設定15.1 の左右の辺を補題14.6a に従って元ごとに計算する。
mathlib は拡大先の係数環を左因子に置くため、本文の単位を `1 ⊗ x` と書く。
係数制限後の元には対象を明記し、同じ台集合上の R 作用と S 作用を区別する。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Beck.Free
variable {R S : Type u} [CommRing R] [CommRing S] (b : R →+* S)

/-- 例15.2a の環射 `b` と S 代数 `A` に対する `restrict` の API 補題。
制限後の構造射は `b` と元の構造射の合成である。 -/
theorem restrict_obj_algebraMap (A : AlgCat.{u} S) (r : R) :
    algebraMap R ((restrict b).obj A) r = algebraMap S A (b r) := rfl

/-- 例15.2a の環射 `b` に沿う `restrict` の API 補題。
S 代数 `A` の元への R 作用は `b` を介した S 作用である。 -/
theorem restrict_obj_smul (A : AlgCat.{u} S) (r : R) (x : A) :
    r • (show (restrict b).obj A from x) = b r • x := rfl

/-- 例15.2a の環射 `b` と任意の S 代数射に対する `restrict` の API 補題。
制限前後で台集合の写像は一致する。 -/
theorem restrict_map_apply {A B : AlgCat.{u} S} (f : A ⟶ B) (x : A) :
    (restrict b).map f x = f x := rfl

/-- 例15.2a の左辺の係数随伴の API 補題。本文の環射と R 加群に対し、
補題14.6a の単位を加群の係数拡大で計算する。 -/
theorem module_unit_apply (M : ModuleCat.{u} R) (x : M) :
    letI := b.toAlgebra
    (ModuleCat.extendRestrictScalarsAdj b).unit.app M x = (1 : S) ⊗ₜ[R] x :=
  ModuleCat.extendRestrictScalarsAdj_unit_app_apply b M x

/-- 例15.2a の左辺の係数随伴の API 補題。本文の環射と S 加群に対し、
定理15.2 の mate に現れる余単位をスカラー作用で表す。 -/
theorem module_counit_tmul (X : ModuleCat.{u} S) (s : S) (x : X) :
    letI := b.toAlgebra
    (ModuleCat.extendRestrictScalarsAdj b).counit.app X
      (s ⊗ₜ[R] (show (ModuleCat.restrictScalars b).obj X from x)) = s • x := rfl

/-- 例15.2a の右辺の `changeAdj` の API 補題。本文の環射と R 代数に対し、
定理15.2 の mate に現れる単位を恒等射の係数制限から得る。 -/
theorem change_unit_apply (A : AlgCat.{u} R) (x : A) :
    letI := b.toAlgebra
    (changeAdj b).unit.app A x = (1 : S) ⊗ₜ[R] x :=
  specialize_apply b (A := A) (B := base b A) (𝟙 _) x

/-- 例15.2a の右辺の `changeAdj` の API 補題。本文の環射と S 代数に対し、
補題14.6a の余単位を恒等射の延長から得る。 -/
theorem change_counit_tmul (B : AlgCat.{u} S) (s : S) (x : B) :
    letI := b.toAlgebra
    (changeAdj b).counit.app B
      (s ⊗ₜ[R] (show (restrict b).obj B from x)) = s • x :=
  prolong_apply b (A := (restrict b).obj B) (B := B) (𝟙 _) s x

end SHIGURE.Transport.Beck.Free
