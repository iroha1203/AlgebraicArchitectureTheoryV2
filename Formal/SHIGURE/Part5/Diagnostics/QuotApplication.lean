import Formal.SHIGURE.Part5.Diagnostics.QuotLong
import Formal.SHIGURE.Part5.Diagnostics.ImageApplication

/-!
# 定理16.6　診断ラベルの可視セルと退化部分

## Implementation notes

固定した診断ラベルで構成16.5 の分解に短完全列を接続する。支持を制限するときは可視セルを取り直して同じ原始対応を使う。
-/

open CategoryTheory HomologicalComplex
universe u v w y z
noncomputable section
namespace SHIGURE.Diagnostic.Input
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {K M : Cells.{z}}
  (P : Input D K T) (Q : Input D M U)
  (m : CellMap K M)
  (ρ : T → U) (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible)
  (hs : m.MapsSupport ρ P.support Q.support)

open Image

/-- 定理16.6 の短完全列と一次の単射を、命題16.2 の粗視化と支持条件の下で可視セルに適用する。 -/
theorem component_exact (a : Label D.value) :
    let k := labelMap P Q m ρ hq hs a
    let hk := labelMap_compatible P Q m ρ hq hs hm a
    Three.map (component P Q ℚ m ρ hq hm hs a) = eta k hk ≫ eps k hk ∧
      (Image.sequence k hk).ShortExact ∧ Function.Injective (Image.b k hk) :=
  ⟨(component_decompose P Q m ρ hq hm hs a).1, Image.shortExact _ _, b_injective _ _⟩

/-- 定理16.6 の支持別適用。粗側の部分集合の標準逆像を使う。 -/
theorem restrict_exact (B : Set U) (a : Label D.value) :
    let P' := P.restrict (ρ ⁻¹' B)
    let Q' := Q.restrict B
    let ht := hs.restrict (Set.mapsTo_preimage ρ B)
    let k := labelMap P' Q' m ρ hq ht a
    let hk := labelMap_compatible P' Q' m ρ hq ht hm a
    Three.map (component P' Q' ℚ m ρ hq hm ht a) = eta k hk ≫ eps k hk ∧
      (Image.sequence k hk).ShortExact ∧ Function.Injective (Image.b k hk) :=
  component_exact _ _ _ _ _ _ _ _

end SHIGURE.Diagnostic.Input
