import Formal.SHIGURE.Part5.Diagnostics.ImageInjective
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonSupport

/-!
# 構成16.5　指定ラベルと支持制限での因子分解

## Implementation notes

命題16.2 の成分を直接使い、一般のセル対応の双対で構成した射と同定する。支持部分集合は粗側で固定し、細側では逆像を取る。
-/

open CategoryTheory HomologicalComplex
universe u v w y z r t
noncomputable section
namespace SHIGURE.Diagnostic.Input
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {V : Type t} {K M N : Cells.{z}}
  (P : Input D K T) (Q : Input D M U) (R : Input D N V)
  (m : CellMap K M) (n : CellMap M N)
  (ρ : T → U) (σ : U → V) (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible)
  (hs : m.MapsSupport ρ P.support Q.support)

open Image

/-- 構成16.5 の適用。命題16.2 の粗視化、辺・面整合、支持整合から各ラベルで
同じ分解と各次数の単射性を得る。 -/
theorem component_decompose (a : Label D.value) :
    let k := labelMap P Q m ρ hq hs a
    let hk := labelMap_compatible P Q m ρ hq hs hm a
    Three.map (component P Q ℚ m ρ hq hm hs a) = eta k hk ≫ eps k hk ∧
      ∀ i, Function.Injective ((eps k hk).f i) :=
  ⟨decompose _ _, eps_injective _ _⟩

/-- 構成16.5 の支持部分集合への適用。命題16.2 の標準逆像で支持を制限する。 -/
theorem restrict_decompose (B : Set U) (a : Label D.value) :
    let P' := P.restrict (ρ ⁻¹' B)
    let Q' := Q.restrict B
    let ht := hs.restrict (Set.mapsTo_preimage ρ B)
    let k := labelMap P' Q' m ρ hq ht a
    let hk := labelMap_compatible P' Q' m ρ hq ht hm a
    Three.map (component P' Q' ℚ m ρ hq hm ht a) = eta k hk ≫ eps k hk ∧
      ∀ i, Function.Injective ((eps k hk).f i) :=
  component_decompose _ _ _ _ _ _ _ _

end SHIGURE.Diagnostic.Input
