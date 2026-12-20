import Formal.SHIGURE.Part5.Geometry.IndicatorRead
import Formal.SHIGURE.Part5.Geometry.ScalarDimension

/-!
# 補題D.2　空条件列の二つの実例と茎

## Implementation notes

三辺の値を同じ零にしたまま全支持の値を 1 と 0 に変える。
幾何点で評価した値と実際の茎を共通に使い、周期を取る条件が変わることを確かめる。
-/

open AlgebraicGeometry CategoryTheory SHIGURE.SmallEtale
noncomputable section
namespace SHIGURE.Diagnostic.Indicator
variable {k Ω : Type} [Field k] [Field Ω] (h : k) (x : Spec (.of Ω) ⟶ Spec (.of k)) [IsAlgClosed Ω]

/-- 補題D.2 の空条件列を実際の体上に置く。 -/
abbrev testRead := read (r := 0) Fin.elim0 h

/-- 補題D.2 の空条件列を定理16.9 の幾何点で評価する。 -/
abbrev sample (s : Source 0) := ULift.up.{1} (atPoint x (testRead h s))

/-- 補題D.2 の最初の辺の零ラベル。 -/
def testLabel : Value (sample h x) :=
  ⟨(), 0, some 0, by
    apply ULift.ext
    change atPoint x (testRead h (some 0)) = 0
    rw [testRead, read_zero, map_zero]⟩

omit [IsAlgClosed Ω] in
/-- 補題D.2 の空条件列で h が単位元なら全辺が零で全支持だけ値が異なる。 -/
theorem active_one : Active (sample 1 x) (testLabel 1 x) := by
  constructor
  · intro e
    have : (0 : Ω) = atPoint x 1 := congrArg ULift.down e
    exact zero_ne_one (this.trans (map_one _))
  · intro j
    apply ULift.ext
    change atPoint x (testRead 1 (some j)) = 0
    simp [testRead, read_some]
    exact fun hp hq => (hp.ne hq.symm).elim

omit [IsAlgClosed Ω] in
/-- 補題D.2 の空条件列で h も零なら全支持と値が一致する。 -/
theorem inactive_zero : ¬ Active (sample 0 x) (testLabel 0 x) := by
  intro e
  apply e.1
  apply ULift.ext
  exact (map_zero (atPoint x)).symm

/-- 補題D.2 の空条件列で、定理16.9 の実際の茎から同じ入力へ移る。 -/
def testFiberIso (Λ : Type) [CommRing Λ] :
    RootFamily.scalarFiber (readings (testRead h)) Λ (support 0) (mono 0) x ≅
      (diagram (sample h x)).complex Λ :=
  RootFamily.scalarFiberIso _ _ _ _ _

end SHIGURE.Diagnostic.Indicator
