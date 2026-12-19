import Formal.SHIGURE.Part5.Transport.MateFreeConstant

/-!
# 例15.2a　零加群での比較と整数の包含

## Implementation notes

本文の零加群を `Subsingleton` で表し、係数制限の前後で同じ構成を使う。
次数零への射影には mathlib の `TensorAlgebra.algebraMapInv` を使う。
次数零の元の計算だけでは比較全体の単射性を判定できないため、自由代数の
普遍性から射影の逆を与え、比較の台写像を二つの同型と係数射の合成で表す。
-/

universe u
noncomputable section
namespace SHIGURE.Transport.Beck.Free

section Zero

variable (R : Type*) [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M]
  [Subsingleton M]

/-- 例15.2a の零加群の自由代数を係数環と同定する API。
零加群の仮定から `LinearMap.uniqueOfLeft` が生成元上の一致を与える。 -/
def zeroEquiv : TensorAlgebra R M ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom TensorAlgebra.algebraMapInv (Algebra.ofId R _)
    (AlgHom.ext (TensorAlgebra.algebraMap_leftInverse M))
    (TensorAlgebra.hom_ext (Subsingleton.elim _ _))

/-- 例15.2a の零加群での `zeroEquiv` の計算規則。順方向は次数零への射影。 -/
theorem zeroEquiv_apply (t : TensorAlgebra R M) :
    zeroEquiv R M t = TensorAlgebra.algebraMapInv t := rfl

/-- 例15.2a の零加群での `zeroEquiv` の計算規則。逆方向は係数の挿入。 -/
theorem zeroEquiv_symm_apply (r : R) :
    (zeroEquiv R M).symm r = algebraMap R (TensorAlgebra R M) r := rfl

end Zero

variable {R S : Type u} [CommRing R] [CommRing S] (b : R →+* S)

/-- 例15.2a の零加群での主張。本文の環射と零加群に対し、係数制限は台集合を保つので
両側の自由代数を係数環と同定でき、生成された比較の全体が環射に一致する。 -/
theorem alpha_zero_eq (X : ModuleCat.{u} S) [Subsingleton X] :
    letI : Subsingleton ((ModuleCat.restrictScalars b).obj X) := inferInstanceAs (Subsingleton X)
    ⇑((alpha b).app X) =
      (zeroEquiv S X).symm ∘ b ∘ zeroEquiv R ((ModuleCat.restrictScalars b).obj X) := by
  letI : Subsingleton ((ModuleCat.restrictScalars b).obj X) := inferInstanceAs (Subsingleton X)
  funext t
  obtain ⟨r, rfl⟩ := (zeroEquiv R ((ModuleCat.restrictScalars b).obj X)).symm.surjective t
  rw [Function.comp_apply, Function.comp_apply, AlgEquiv.apply_symm_apply]
  exact alpha_scalar b X r

/-- 例15.2a の具体例。空集合上の関数の一意性が `zeroSpace` の零加群性を与える。
両側を同定すると比較は整数から有理数への包含になる。 -/
theorem alpha_zeroSpace_eq :
    letI : Subsingleton zeroSpace := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
    letI : Subsingleton ((ModuleCat.restrictScalars inclusion).obj zeroSpace) :=
      inferInstanceAs (Subsingleton zeroSpace)
    ⇑((alpha inclusion).app zeroSpace) = (zeroEquiv ℚ zeroSpace).symm ∘ inclusion ∘
      zeroEquiv ℤ ((ModuleCat.restrictScalars inclusion).obj zeroSpace) := by
  letI : Subsingleton zeroSpace := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
  exact alpha_zero_eq inclusion zeroSpace

/-- 例15.2a の包含の単射性。具体環 ℚ の標数零により `Int.cast_injective` を使える。 -/
theorem alpha_zeroSpace_injective : Function.Injective ((alpha inclusion).app zeroSpace) := by
  erw [alpha_zeroSpace_eq, EquivLike.comp_injective, EquivLike.injective_comp]
  exact Int.cast_injective

/-- 例15.2a の包含の非全射性。本文の具体環で 1/2 が整数の像に入らないことを使う。 -/
theorem alpha_zeroSpace_not_surjective : ¬ Function.Surjective ((alpha inclusion).app zeroSpace) := by
  erw [alpha_zeroSpace_eq, EquivLike.comp_surjective, EquivLike.surjective_comp]
  intro h
  obtain ⟨n, hn⟩ := h (1 / 2)
  have e : (2 : ℚ) * n = 1 := by
    change (n : ℚ) = 1 / 2 at hn
    rw [hn]
    norm_num
  have : 2 * n = 1 := by exact_mod_cast e
  omega

end SHIGURE.Transport.Beck.Free
