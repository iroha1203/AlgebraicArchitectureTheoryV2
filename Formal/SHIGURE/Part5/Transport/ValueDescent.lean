import Formal.SHIGURE.Part4.HomologicalFoundations.TorLow
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# 第14章 §14.6　部分操作の値の降下

Implementation notes. 定義域には `Submodule.baseChange`、すなわちテンソル後の包含の像を使う。
値を指定する元はテンソル積全体を動く。像への全射を通る因子分解を先に S 線形に作り、
その核だけを付録 C.3 の R 線形な連結射と比較する。これにより包含の単射性を要求せずに済む。
-/

noncomputable section
namespace SHIGURE.LinearDomain
open CategoryTheory DerivedTensor
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- 命題14.15 の係数列。指定部分加群とその商をそのまま用いる。 -/
def domainSequence (U : Submodule R M) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom U.subtype) (ModuleCat.ofHom U.mkQ)
    (ModuleCat.hom_ext (DFunLike.ext _ _ (LinearMap.exact_subtype_mkQ U).apply_apply_eq_zero))

/-- 命題14.15 で連結射を作るための短完全性。 -/
theorem domainSequence_shortExact (U : Submodule R M) : (domainSequence U).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    (LinearMap.exact_subtype_mkQ U)
  mono_f := (ModuleCat.mono_iff_injective _).mpr U.subtype_injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr U.mkQ_surjective

variable (S : Type u) [CommRing S] [Algebra R S] (U : Submodule R M)

/-- 命題14.15 の連結射。終域を通常のテンソル積として公開する。 -/
def domainConnecting :
    tor (ModuleCat.of R S) (ModuleCat.of R (M ⧸ U)) 1 →ₗ[R] S ⊗[R] U :=
  (connecting (ModuleCat.of R S) (domainSequence_shortExact U)).hom

/-- 付録 C.3 の完全性により、像定義域へ移ると消える元を全て検出する。 -/
theorem baseChange_subtype_eq_zero_iff (x : S ⊗[R] U) :
    U.subtype.baseChange S x = 0 ↔ x ∈ LinearMap.range (domainConnecting S U) :=
  exact_connecting (ModuleCat.of R S) (domainSequence_shortExact U) x

/-- 命題14.15 の因子分解。核を消す写像は像上にただ一つの値を定める。 -/
private theorem factor_range {E : Type u} [AddCommGroup E] [Module R E]
    (p : E →ₗ[R] M) (v : E →ₗ[R] N) :
    (∃! g : LinearMap.range p →ₗ[R] N, ∀ x, g (p.rangeRestrict x) = v x) ↔
      LinearMap.ker p ≤ LinearMap.ker v := by
  constructor
  · rintro ⟨g, hg, _⟩ x hx
    have h : p.rangeRestrict x = 0 := Subtype.ext (LinearMap.mem_ker.mp hx)
    rw [LinearMap.mem_ker, ← hg, h, map_zero]
  · intro h
    let g := ((LinearMap.ker p).liftQ v h).comp p.quotKerEquivRange.symm.toLinearMap
    have hg (x : E) : g (p.rangeRestrict x) = v x := by
      change (LinearMap.ker p).liftQ v h (p.quotKerEquivRange.symm ⟨p x, LinearMap.mem_range_self p x⟩) = _
      rw [LinearMap.quotKerEquivRange_symm_apply_image]
      rfl
    refine ⟨g, hg, fun k hk => ?_⟩
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := p.surjective_rangeRestrict y
    exact (hk x).trans (hg x).symm

/-- 命題14.15。任意の係数変更で、値の一意降下は連結像の消滅と同値。 -/
theorem existsUnique_value_iff (f : U →ₗ[R] N) :
    (∃! g : U.baseChange S →ₗ[S] S ⊗[R] N,
      ∀ x, g ((U.subtype.baseChange S).rangeRestrict x) = f.baseChange S x) ↔
      ∀ x ∈ LinearMap.range (domainConnecting S U), f.baseChange S x = 0 := by
  refine (factor_range (U.subtype.baseChange S) (f.baseChange S)).trans ?_
  constructor
  · intro h x hx
    exact LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr
      ((baseChange_subtype_eq_zero_iff S U x).mpr hx)))
  · intro h x hx
    exact LinearMap.mem_ker.mpr
      (h x ((baseChange_subtype_eq_zero_iff S U x).mp (LinearMap.mem_ker.mp hx)))

/-- 命題14.15 の存在判定。任意の降下から連結像の消滅が従う。 -/
theorem exists_value_iff (f : U →ₗ[R] N) :
    (∃ g : U.baseChange S →ₗ[S] S ⊗[R] N,
      ∀ x, g ((U.subtype.baseChange S).rangeRestrict x) = f.baseChange S x) ↔
      ∀ x ∈ LinearMap.range (domainConnecting S U), f.baseChange S x = 0 := by
  constructor
  · rintro ⟨g, hg⟩ x hx
    have h : (U.subtype.baseChange S).rangeRestrict x = 0 :=
      Subtype.ext ((baseChange_subtype_eq_zero_iff S U x).mpr hx)
    rw [← hg, h, map_zero]
  · exact fun h => ((existsUnique_value_iff S U f).mpr h).exists

end SHIGURE.LinearDomain
