import Formal.SHIGURE.Part5.Geometry.CopyFamily
import Formal.SHIGURE.Part5.Geometry.IndicatorTest

/-!
# 定理D.3　同じ値を持つ二つのコピーの分離

## Implementation notes

補題D.2 の空条件列を二つ取り、閉路も全支持も同じ零を読むようにする。
同じ値のラベルが一つでも、コピーごとに読める頂点が区別されることを、
定義16.1 の支持と構成16.8 の複体の茎で検査する。
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace SHIGURE.Diagnostic.Copies

variable (k : Type) [Field k]

/-- 定理D.3 の二つの同じ読み出し。 -/
abbrev pair := fun _ : Bool => Indicator.testRead (0 : k)

/-- 定理D.3 の二つの三角形の支持。 -/
abbrev paired := fun _ : Bool => Indicator.support 0

/-- 定理D.3 の二つのコピーの支持が満たす構成16.8 の条件。 -/
theorem paired_mono (i : Bool) : (paired i).FaceMono := Indicator.mono 0

/-- 定理D.3 の同じ全支持値の二つの Source が、異なるコピーにあることで区別される。 -/
theorem visible_copy (i j : Bool) :
    (⟨j, none⟩ ∈ (diagram paired paired_mono (pair k)).support.v ⟨i, (0 : Indicator.Vertex 0)⟩ ∧
      readings (pair k) () ⟨j, none⟩ = 0) ↔ i = j := by
  constructor
  · rintro ⟨⟨s, _, e⟩, _⟩
    exact congrArg Sigma.fst e
  · rintro rfl
    exact ⟨⟨none, Indicator.none_mem (r := 0) 0, rfl⟩, rfl⟩

/-- 定理D.3 の同じ零を読む支持でも、同じコピーと異なるコピーで可視性が異なる。 -/
theorem separate :
    (⟨false, none⟩ ∈ (diagram paired paired_mono (pair k)).support.v ⟨false, (0 : Indicator.Vertex 0)⟩ ∧
      readings (pair k) () ⟨false, none⟩ = 0) ∧
    ¬ (⟨true, none⟩ ∈ (diagram paired paired_mono (pair k)).support.v ⟨false, (0 : Indicator.Vertex 0)⟩ ∧
      readings (pair k) () ⟨true, none⟩ = 0) :=
  ⟨(visible_copy k false false).mpr rfl, fun e => Bool.false_ne_true ((visible_copy k _ _).mp e)⟩

/-- 定理D.3 の二つのコピーを含む茎に定理16.9 を適用する。 -/
def pairFiberIso {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of k))
    (Λ : Type) [CommRing Λ] :
    RootFamily.scalarFiber (readings (pair k)) Λ (support paired) (mono paired paired_mono) x ≅
      (diagram paired paired_mono (fun i s => ULift.up.{1} (SmallEtale.atPoint x (pair k i s)))).complex Λ :=
  RootFamily.scalarFiberIso _ _ _ _ _

end SHIGURE.Diagnostic.Copies
