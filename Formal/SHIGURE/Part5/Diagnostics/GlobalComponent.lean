import Formal.SHIGURE.Part5.Diagnostics.GlobalFocus
import Formal.SHIGURE.Part5.Diagnostics.GlobalConjugate

/-!
# 定理16.25　各成分での大域一次判定

## Implementation notes

各 Law 値のセル複体を単一ラベルの複体と比較する。同型性と欠損の両方で、始域・終域の評価同型を通して元の比較に戻る。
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

variable (l : Label D.value) (A B : Set U)
    (ha : Function.Bijective (homologyMap (cellComparison P Q k m ρ hq hm hs l A) 1).hom)
    (hb : Function.Bijective (homologyMap (cellComparison P Q k m ρ hq hm hs l B) 1).hom)

/-- 定理16.25 の一成分での q。両領域の選択に同じ値を使う。 -/
abbrev componentQ := ((ofInput P).focus l).qMap ((ofInput Q).focus l)
  k m ρ hm hs (fun _ => P.maps_label Q ρ hq l) A B

/-- 定理16.25 の一成分での Z。二領域で同じセルが見えることを使う。 -/
abbrev componentLost := ((ofInput P).focus l).lostSpace ((ofInput Q).focus l)
  k m ρ hm hs (fun _ => P.maps_label Q ρ hq l) A B

include ha hb in
/-- 定理16.25 の各 Law 値での判定。命題16.2 の単独のセル比較で述べる。 -/
theorem component_iff :
    Function.Bijective (homologyMap (cellComparison P Q k m ρ hq hm hs l (A ∪ B)) 1).hom ↔
      Function.Bijective (componentQ P Q k m ρ hq hm hs l A B) ∧
        componentLost P Q k m ρ hq hm hs l A B = ⊥ := by
  rw [← focus_bijective_iff]
  exact ((ofInput P).focus l).global_iff ((ofInput Q).focus l)
    k m ρ hm hs (fun _ => P.maps_label Q ρ hq l) A B
    ((focus_bijective_iff P Q k m ρ hq hm hs l A).mpr ha)
    ((focus_bijective_iff P Q k m ρ hq hm hs l B).mpr hb)

include ha hb in
/-- 定理16.25 の各 Law 値での有限次元欠損。誘導同型を通して元の比較の欠損を計算する。 -/
theorem component_defect :
    let q := componentQ P Q k m ρ hq hm hs l A B
    let Z := componentLost P Q k m ρ hq hm hs l A B
    defect (homologyMap (cellComparison P Q k m ρ hq hm hs l (A ∪ B)) 1).hom =
      (Module.finrank k q.ker, Module.finrank k (Coker q) + Module.finrank k Z) := by
  let H := homologyFunctor (ModuleCat.{max u r} k) (ComplexShape.up ℤ) 1
  let d := (H.mapIso ((((ofInput Q).focus l).part (A ∪ B)).unitIso k)).toLinearEquiv
  let e := (H.mapIso ((((ofInput P).focus l).part (ρ ⁻¹' (A ∪ B))).unitIso k)).toLinearEquiv
  have h := congrArg (fun f => homologyMap f 1)
    (cellComparison_comm P Q k m ρ hq hm hs l (A ∪ B))
  dsimp only at h
  rw [homologyMap_comp,homologyMap_comp] at h
  refine Eq.trans ?_ (((ofInput P).focus l).global_defect ((ofInput Q).focus l)
    k m ρ hm hs (fun _ => P.maps_label Q ρ hq l) A B
    ((focus_bijective_iff P Q k m ρ hq hm hs l A).mpr ha)
    ((focus_bijective_iff P Q k m ρ hq hm hs l B).mpr hb))
  exact (Global.defect_congr _ _ d e (ConcreteCategory.congr_hom h)).symm

end SHIGURE.Diagnostic.Gluing
