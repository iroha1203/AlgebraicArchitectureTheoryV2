import Formal.SHIGURE.Part5.Transport.TensorConstraint

/-!
# 定理14.2　制約の評価と係数変更の比較

## Implementation notes

`Constraint.eval` の各構成を、入力と出力の比較同型が作る可換図式で扱う。
逆像は商写像との合成の核で表す。商写像自身の核と像の比較には右完全性が
使えるため、平坦性を仮定せず、式に現れる核と交差だけに交換条件を課す。
-/

open scoped TensorProduct
universe u
namespace SHIGURE.Transport.TensorClause

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {M N M' N' : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  (e : (R ⊗[k] M) ≃ₗ[R] M') (d : (R ⊗[k] N) ≃ₗ[R] N')
  (f : M →ₗ[k] N) (g : M' →ₗ[R] N')

/-- 定理14.2 の `Constraint.both` 用補題。指定した交差の交換性と比較同型の単射性を使う。 -/
theorem map_baseChange_inf (U V : Submodule k M)
    (hinf : (U ⊓ V : Submodule k M).baseChange R = U.baseChange R ⊓ V.baseChange R) :
    ((U ⊓ V : Submodule k M).baseChange R).map e.toLinearMap =
      (U.baseChange R).map e.toLinearMap ⊓ (V.baseChange R).map e.toLinearMap := by
  rw [hinf, Submodule.map_inf _ e.injective]

/-- 定理14.2 の `Constraint.ker` 用補題。項の評価の可換性とその核の交換性を使う。 -/
theorem map_baseChange_ker (h : d.toLinearMap.comp (f.baseChange R) = g.comp e.toLinearMap)
    (hker : (LinearMap.ker f).baseChange R = LinearMap.ker (f.baseChange R)) :
    ((LinearMap.ker f).baseChange R).map e.toLinearMap = LinearMap.ker g := by
  rw [hker, ← LinearEquiv.ker_comp d (f.baseChange R), h, LinearMap.ker_comp]
  exact Submodule.map_comap_eq_of_surjective (f := e.toLinearMap) e.surjective _

/-- 定理14.2 の `Constraint.image` 用補題。項の評価の可換性と像の係数変更公式を使う。 -/
theorem map_baseChange_map (h : d.toLinearMap.comp (f.baseChange R) = g.comp e.toLinearMap)
    (V : Submodule k M) :
    ((V.map f).baseChange R).map d.toLinearMap = ((V.baseChange R).map e.toLinearMap).map g := by
  rw [LinearDomain.baseChange_map, ← Submodule.map_comp, h, Submodule.map_comp]

/-- 定理14.2 の `Constraint.preimage` 用補題。項の評価の可換性と
商写像との合成に対する `Constraint.Compatible` の核の条件を使う。 -/
theorem map_baseChange_comap (h : d.toLinearMap.comp (f.baseChange R) = g.comp e.toLinearMap)
    (U : Submodule k N)
    (hker : (LinearMap.ker (U.mkQ.comp f)).baseChange R =
      LinearMap.ker ((U.mkQ.comp f).baseChange R)) :
    ((U.comap f).baseChange R).map e.toLinearMap =
      ((U.baseChange R).map d.toLinearMap).comap g := by
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, LinearMap.baseChange_comp, LinearMap.ker_comp,
    Intersection.ker_mkQ_baseChange] at hker
  apply Submodule.comap_injective_of_surjective (f := e.toLinearMap) e.surjective
  rw [Submodule.comap_map_eq_of_injective (f := e.toLinearMap) e.injective, hker,
    ← Submodule.comap_comp e.toLinearMap g, ← h, Submodule.comap_comp,
    Submodule.comap_map_eq_of_injective (f := d.toLinearMap) d.injective]

end SHIGURE.Transport.TensorClause
