import Formal.SHIGURE.Part5.Transport.IntersectionCriterion
import Mathlib.Data.Fintype.Lattice

/-!
# 第14章 §14.6　平坦な係数変更での核・像・有限交差

Implementation notes. 定義域の比較は周囲加群内での等式にする。これで連言の各項を
同じ加群で交差できる。二項交差の保存には付録 C.10 の対角写像の単射性を用いる。
-/

namespace SHIGURE.LinearDomain
open Intersection

universe u
variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (S : Type u) [CommRing S] [Algebra R S]

/-- 命題14.16 の像の等式には右完全性だけで足りる。 -/
theorem range_baseChange (f : M →ₗ[R] N) :
    LinearMap.range (f.baseChange S) = (LinearMap.range f).baseChange S := by
  have h : Function.Exact (f.baseChange S) ((LinearMap.range f).mkQ.baseChange S) :=
    lTensor_exact S (LinearMap.exact_map_mkQ_range f) (LinearMap.range f).mkQ_surjective
  exact h.linearMap_ker_eq.symm.trans (ker_mkQ_baseChange S _)

/-- 命題14.16 の存在量化に使う射影像の比較。任意の線形写像に適用できる。 -/
theorem baseChange_map (U : Submodule R M) (f : M →ₗ[R] N) :
    (U.map f).baseChange S = (U.baseChange S).map (f.baseChange S) := by
  have he : U.map f = LinearMap.range (f.comp U.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [he, ← range_baseChange, LinearMap.baseChange_comp, LinearMap.range_comp]
  rfl

variable [Module.Flat R S]

/-- 命題14.16。平坦性で線形方程式の解部分加群を保つ。 -/
theorem ker_baseChange (f : M →ₗ[R] N) :
    LinearMap.ker (f.baseChange S) = (LinearMap.ker f).baseChange S := by
  have h : Function.Exact ((LinearMap.ker f).subtype.baseChange S) (f.baseChange S) :=
    Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map f)
  exact h.linearMap_ker_eq

/-- 命題14.16。平坦性で二つの定義域の交差増分が零になる。 -/
theorem baseChange_inf (U V : Submodule R M) :
    (U ⊓ V : Submodule R M).baseChange S = U.baseChange S ⊓ V.baseChange S := by
  apply (gain_subsingleton_iff S U V).mp
  have hi : Function.Injective ((diagonal U V).baseChange S) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := S)
      (diagonal U V) (diagonal_injective U V)
  constructor
  intro x y
  apply (gainEquiv S U V).injective
  apply Subtype.ext
  apply hi
  exact (LinearMap.mem_ker.mp (gainEquiv S U V x).property).trans
    (LinearMap.mem_ker.mp (gainEquiv S U V y).property).symm

/-- 命題14.16 の有限交差。空連言は周囲加群全体を与える。 -/
theorem baseChange_iInf {ι : Type*} [Finite ι] (U : ι → Submodule R M) :
    (⨅ i, U i).baseChange S = ⨅ i, (U i).baseChange S := by
  letI := Fintype.ofFinite ι
  let b : InfTopHom (Submodule R M) (Submodule S (TensorProduct R S M)) :=
    ⟨⟨fun p => p.baseChange S, baseChange_inf S⟩, Submodule.baseChange_top S⟩
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf b Finset.univ U

end SHIGURE.LinearDomain
