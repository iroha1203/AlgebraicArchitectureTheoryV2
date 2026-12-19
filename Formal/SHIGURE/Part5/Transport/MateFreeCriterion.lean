import Formal.SHIGURE.Part5.Transport.MateFreeZero

/-!
# 例15.2a　零加群での比較が可逆になる条件

## Implementation notes

`AlgCat` の忘却関手が同型を反映することを使い、比較の台写像を
`alpha_zero_eq` で計算する。個々の係数射に対して逆射を選ぶ方法では、
すべての零加群に共通する可逆性の条件が見えにくい。
-/

open CategoryTheory
universe u
namespace SHIGURE.Transport.Beck.Free

/-- 例15.2a の可逆性判定。本文の環射と零加群に対し、両端の自由代数を
`zeroEquiv` で同定すると、係数射の全単射性が必要十分になる。 -/
theorem alpha_zero_isIso_iff {R S : Type u} [CommRing R] [CommRing S]
    (b : R →+* S) (X : ModuleCat.{u} S) [Subsingleton X] :
    IsIso ((alpha b).app X) ↔ Function.Bijective b := by
  rw [ConcreteCategory.isIso_iff_bijective, alpha_zero_eq]
  erw [EquivLike.comp_bijective, EquivLike.bijective_comp]

/-- 例15.2a の `zeroSpace` で係数射を恒等射にした肯定例。
空集合からの関数の一意性と恒等写像の全単射性を使う。 -/
theorem alpha_id_zeroSpace_isIso : IsIso ((alpha (RingHom.id ℚ)).app zeroSpace) := by
  letI : Subsingleton zeroSpace := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
  exact (alpha_zero_isIso_iff (RingHom.id ℚ) zeroSpace).mpr Function.bijective_id

/-- 例15.2a の否定例は本文の零加群の表示によらない。
具体的な `zeroSpace` での `alpha_noniso` から同じ包含に沿う全零加群での非可逆性を得る。 -/
theorem alpha_inclusion_zero_noniso (X : ModuleCat.{0} ℚ) [Subsingleton X] :
    ¬ IsIso ((alpha inclusion).app X) := by
  letI : Subsingleton zeroSpace := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
  exact (alpha_zero_isIso_iff inclusion X).not.mpr
    ((alpha_zero_isIso_iff inclusion zeroSpace).not.mp alpha_noniso)

end SHIGURE.Transport.Beck.Free
