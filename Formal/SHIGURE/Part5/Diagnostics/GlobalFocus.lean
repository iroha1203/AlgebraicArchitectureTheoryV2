import Formal.SHIGURE.Part5.Diagnostics.GlobalLaw

/-!
# 定理16.25　Law 値の比較と単一ラベルの同型

## Implementation notes

定理16.24 の一成分の複体同型から一次の同型を得て、射の全単射性を比較する。微分と可換する同型を使うので、一次の関数だけの判定に縮めない。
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

/-- 定理16.25 の一つの値における命題16.2 の実際のセル系の比較。 -/
abbrev cellComparison :=
  Three.map ((P.restrict (ρ ⁻¹' X)).component (Q.restrict X) k m ρ hq hm
    (hs.restrict (Set.mapsTo_preimage ρ X)) l)

/-- 定理16.25 の一ラベルで選んだ比較と、成分のセル比較の自然性。 -/
theorem cellComparison_comm :
    ((ofInput P).focus l).partMap ((ofInput Q).focus l) k m ρ hm hs
        (fun _ => P.maps_label Q ρ hq l) X ≫
      ((((ofInput P).focus l).part (ρ ⁻¹' X)).unitIso k).hom =
    ((((ofInput Q).focus l).part X).unitIso k).hom ≫
      cellComparison P Q k m ρ hq hm hs l X :=
  (((ofInput P).focus l).part (ρ ⁻¹' X)).unitIso_naturality
    (((ofInput Q).focus l).part X) k m ρ hm (hs.restrict (Set.mapsTo_preimage ρ X))
    (fun _ => P.maps_label Q ρ hq l)

/-- 定理16.25 の成分の同型判定を単一ラベルの列と同定する。 -/
theorem focus_bijective_iff :
    Function.Bijective (((ofInput P).focus l).comparisonOne ((ofInput Q).focus l)
      k m ρ hm hs (fun _ => P.maps_label Q ρ hq l) X) ↔
    Function.Bijective (homologyMap (cellComparison P Q k m ρ hq hm hs l X) 1).hom := by
  let H := homologyFunctor (ModuleCat.{max u r} k) (ComplexShape.up ℤ) 1
  let e := (H.mapIso ((((ofInput P).focus l).part (ρ ⁻¹' X)).unitIso k)).toLinearEquiv
  let d := (H.mapIso ((((ofInput Q).focus l).part X).unitIso k)).toLinearEquiv
  rw [← Equiv.comp_bijective _ e.toEquiv, ← Equiv.bijective_comp d.toEquiv]
  apply iff_of_eq
  apply congrArg Function.Bijective
  have h := congrArg (fun f => homologyMap f 1) (cellComparison_comm P Q k m ρ hq hm hs l X)
  dsimp only at h
  rw [homologyMap_comp,homologyMap_comp] at h
  exact funext (ConcreteCategory.congr_hom h)

end SHIGURE.Diagnostic.Gluing
