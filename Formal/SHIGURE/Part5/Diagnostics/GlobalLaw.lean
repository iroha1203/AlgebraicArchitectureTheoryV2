import Formal.SHIGURE.Part5.Diagnostics.GlobalCriterion
import Formal.SHIGURE.Part5.Diagnostics.MayerLaw

/-!
# 定理16.25　Law 族の大域一次比較

## Implementation notes

元の reading は固定し、支持に領域を交差させて得る命題16.2 の比較を使う。値集合は粗視化の式に沿って保存され、定義16.1 の有限性により欠損公式が使える。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
open HomologicalComplex Global Defect
variable {S L : Type i} {W : L → Type*} {D : ReadingData S L W}
    (P : Input D K T) (Q : Input D M U) (k : Type r) [Field k]
    (m : CellMap K M) (ρ : T → U) (hq : Q.q = ρ ∘ P.q)
    (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support)

/-- 定理16.25 の T は支持制限後の命題16.2 の比較の一次誘導射。 -/
abbrev lawOne (X : Set U) :=
  (homologyMap ((P.restrict (ρ ⁻¹' X)).comparison (Q.restrict X) k m ρ hq hm
    (hs.restrict (Set.mapsTo_preimage ρ X))) 1).hom

variable (A B : Set U) (ha : Function.Bijective (lawOne P Q k m ρ hq hm hs A))
    (hb : Function.Bijective (lawOne P Q k m ρ hq hm hs B))

include ha hb in
/-- 定理16.25 の Law 族全体の同型判定。仮定は二領域の命題16.2 の局所比較について置く。 -/
theorem law_iff :
    Function.Bijective (lawOne P Q k m ρ hq hm hs (A ∪ B)) ↔
      Function.Bijective ((ofInput P).qMap (ofInput Q) k m ρ hm hs
        (P.maps_label Q ρ hq) A B) ∧
      (ofInput P).lostSpace (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B = ⊥ :=
  (ofInput P).global_iff (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B ha hb

include ha hb in
/-- 定理16.25 の Law 族全体での欠損。ラベルの有限性を入力から導く。 -/
theorem law_defect :
    let q := (ofInput P).qMap (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B
    let Z := (ofInput P).lostSpace (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B
    defect (lawOne P Q k m ρ hq hm hs (A ∪ B)) =
      (Module.finrank k q.ker, Module.finrank k (Coker q) + Module.finrank k Z) := by
  letI := P.finite_labels
  exact (ofInput P).global_defect (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) A B ha hb

end SHIGURE.Diagnostic.Gluing
