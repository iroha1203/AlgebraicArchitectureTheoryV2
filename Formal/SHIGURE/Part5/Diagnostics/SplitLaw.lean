import Formal.SHIGURE.Part5.Diagnostics.SplitMap
import Formal.SHIGURE.Part5.Diagnostics.SplitCell
import Formal.SHIGURE.Part5.Diagnostics.GlobalComponent

/-!
# 定理16.25　Law 族全体と各セル比較の同型判定

## Implementation notes

一元部分集合の評価を通すと、命題16.2 の各セル系の比較と可換になる。ラベルの宇宙と可視セルの宇宙を同一視せずに、有限性を元の入力から得る。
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

variable (l : Label D.value) (X : Set U)

/-- 定理16.25 の一元集合に制限した比較の一次誘導射と、命題16.2 の成分の比較。 -/
theorem single_compare (x : ((((ofInput Q).part X).single l).complex k).homology 1) :
    ((ofInput P).part (ρ ⁻¹' X)).singleEquiv k l (((ofInput P).single l).comparisonOne ((ofInput Q).single l) k m ρ hm hs
      (fun j => P.maps_label Q ρ hq j.val) X x) =
    (homologyMap (cellComparison P Q k m ρ hq hm hs l X) 1).hom (((ofInput Q).part X).singleEquiv k l x) := by
  obtain ⟨z,rfl⟩ := classOf_surjective _ _ x
  let f := ((ofInput P).single l).partMap ((ofInput Q).single l) k m ρ hm hs
    (fun j => P.maps_label Q ρ hq j.val) X
  have h : ((ofInput P).part (ρ ⁻¹' X)).singleCocycle k l (mapCocycle f 1 z) =
      mapCocycle (cellComparison P Q k m ρ hq hm hs l X) 1 (((ofInput Q).part X).singleCocycle k l z) := by
    apply Subtype.ext
    rw [Area.singleCocycle_val, mapCocycle_val, mapCocycle_val, Area.singleCocycle_val]
    rfl
  have e := congrArg (((ofInput P).part (ρ ⁻¹' X)).singleEquiv k l) (homologyMap_classOf f 1 z)
  refine e.trans ?_
  refine (((ofInput P).part (ρ ⁻¹' X)).singleEquiv_classOf k l (mapCocycle f 1 z)).trans ?_
  rw [h, Area.singleEquiv_classOf]
  exact (homologyMap_classOf _ _ _).symm

/-- 定理16.25 の局所仮定は単一ラベルのセル比較の仮定と同値。 -/
theorem single_compare_iff :
    Function.Bijective (((ofInput P).single l).comparisonOne ((ofInput Q).single l) k m ρ hm hs
      (fun j => P.maps_label Q ρ hq j.val) X) ↔
      Function.Bijective (homologyMap (cellComparison P Q k m ρ hq hm hs l X) 1).hom := by
  rw [← Equiv.comp_bijective _ (((ofInput P).part (ρ ⁻¹' X)).singleEquiv k l).toEquiv,
    ← Equiv.bijective_comp (((ofInput Q).part X).singleEquiv k l).toEquiv]
  exact iff_of_eq (congrArg Function.Bijective (funext (single_compare P Q k m ρ hq hm hs l X)))

/-- 定理16.25 の Law 族の局所同型と全 Law 値成分の局所同型は同値。 -/
theorem lawOne_iff_components :
    Function.Bijective (lawOne P Q k m ρ hq hm hs X) ↔
      ∀ j, Function.Bijective (homologyMap (cellComparison P Q k m ρ hq hm hs j X) 1).hom := by
  letI := P.finite_labels
  exact ((ofInput P).comparisonOne_iff (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) X).trans
    (forall_congr' fun j => single_compare_iff P Q k m ρ hq hm hs j X)

end SHIGURE.Diagnostic.Gluing
