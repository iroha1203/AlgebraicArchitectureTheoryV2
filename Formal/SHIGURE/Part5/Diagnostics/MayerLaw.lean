import Formal.SHIGURE.Part5.Diagnostics.MayerRegions
import Formal.SHIGURE.Part5.Diagnostics.GlueFocus

/-!
# 定理16.24　命題16.2 の比較への適用

## Implementation notes

任意のラベル条件での結果を実際の reading の比較に適用する。領域ごとの比較を支持制限後の命題16.2 に置き換え、交差では二つの点を同じ写像で運ぶ。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

open HomologicalComplex CochainComplex
variable {S L : Type i} {W : L → Type*} {D : ReadingData S L W}
    (P : Input D K T) (Q : Input D M U) (Λ : Type r) [CommRing Λ]
    (m : CellMap K M) (ρ : T → U) (hq : Q.q = ρ ∘ P.q)
    (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support)
    (A B : Set U)

/-- 定理16.24 の式(16.24b) で、実際の比較による連結射の可換性。 -/
theorem law_connecting (n : ℤ) :
    (ofInput Q).delta Λ A B n ≫
      homologyMap ((P.restrict (ρ ⁻¹' (A ∪ B))).comparison (Q.restrict (A ∪ B)) Λ m ρ hq hm
        (hs.restrict (Set.mapsTo_preimage ρ (A ∪ B)))) (n+1) =
    homologyMap ((ofInput P).meetMap (ofInput Q) Λ m ρ hm hs
      (P.maps_label Q ρ hq) A B) n ≫
        (ofInput P).delta Λ (ρ ⁻¹' A) (ρ ⁻¹' B) n :=
  (ofInput P).delta_natural Λ n (ofInput Q) m ρ hm hs (P.maps_label Q ρ hq) A B

/-- 定理16.24 の実際の比較錐の短完全列。 -/
theorem law_cone_short :
    ((ofInput P).regions (ofInput Q) Λ m ρ hm hs (P.maps_label Q ρ hq) A B).ShortExact :=
  (ofInput P).regions_short (ofInput Q) Λ m ρ hm hs (P.maps_label Q ρ hq) A B

/-- 定理16.24 の比較錐で各 Law 値の列を取る。値集合の保存は粗視化から従う。 -/
theorem law_component_short (l : Label D.value) :
    (coneRow (lawRowMap P Q l Λ m ρ hq hm hs A B)).ShortExact :=
  coneRow_short ((ofInput Q).focus_short l Λ A B)
    ((ofInput P).focus_short l Λ _ _) (lawRowMap P Q l Λ m ρ hq hm hs A B)

end SHIGURE.Diagnostic.Gluing
