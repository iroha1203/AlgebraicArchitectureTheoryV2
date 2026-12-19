import Formal.SHIGURE.Part5.Diagnostics.OrderedInput
import Formal.SHIGURE.Part5.Diagnostics.OrderedExample
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonComp

/-!
# 構成16.2a　所属列が二つの観測を区別する例

## Implementation notes

第3章の二被覆から得た共通の Law 値だけでは区別できない Source を、所属情報を使って区別する。
-/

noncomputable section
namespace SHIGURE.Diagnostic.CoverExample

open SHIGURE.Chapter3.OmittedLaw Refinement CategoryTheory

/-- 構成16.2a の二被覆の所属情報付き reading。 -/
def enriched (s : Bool) := read data q (bits primitiveCover refs) s

/-- 構成16.2a の所属列を含むと、同じ原始観測と Law 値でも区別できる。 -/
theorem enriched_ne : enriched false ≠ enriched true := by
  intro e
  have h := congrFun (record_eq data q (bits primitiveCover refs) e) false
  have l : bits primitiveCover refs false false := (vertex_iff _ _).mpr rfl
  exact Bool.false_ne_true (by
    have v := (vertex_iff true false).mp (h.mp l)
    exact v.symm)

/-- 構成16.2a の二被覆の各所属条件は reading の値の逆像で復元される。 -/
theorem recovers (i : Bool) :
    enriched ⁻¹' (enriched '' readable primitiveCover refs i) = readable primitiveCover refs i :=
  preimage_vertex data q (bits primitiveCover refs) primitiveCover refs id (fun _ => rfl) i

/-- 構成16.2a の同じ二被覆から所属情報を除くと、頂点で既に逆像の等式が破れる。 -/
theorem lost_membership :
    q ⁻¹' (q '' readable primitiveCover refs false) ≠ readable primitiveCover refs false := by
  intro h
  have t : true ∈ q ⁻¹' (q '' readable primitiveCover refs false) :=
    ⟨false, (vertex_iff _ _).mpr rfl, rfl⟩
  rw [h] at t
  exact Bool.false_ne_true ((vertex_iff true false).mp t).symm

/-- 構成16.2a の二被覆の実例。所属情報を保持した入力を作る。 -/
def orderedInput :=
  letI : LinearOrder primitiveCover.Index := inferInstanceAs (LinearOrder Bool)
  letI : Finite primitiveCover.Index := inferInstanceAs (Finite Bool)
  Refinement.input data q (bits primitiveCover refs) primitiveCover refs

/-- 構成16.2a の実例を命題16.2 の恒等比較に適用する。 -/
theorem enriched_comparison (Λ : Type*) [CommRing Λ] :
    orderedInput.comparison orderedInput Λ (CellMap.identity _) id rfl
      (CellMap.compatible_identity _) (CellMap.maps_identity _) = 𝟙 (orderedInput.complex Λ) :=
  orderedInput.comparison_identity Λ

end SHIGURE.Diagnostic.CoverExample
