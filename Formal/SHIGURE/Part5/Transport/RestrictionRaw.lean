import Formal.SHIGURE.Part5.Transport.RestrictionCandidate
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedData

/-!
# 構成14.10c　生記録の宣言制限と係数変更

## Implementation notes

設定14.9(4) の出力型の可換式を、定義8.5 の残差を検査する前の全記録に対して示す。
意味図式を経由する制限には許容性が必要なので、第8章の保持座標の全単射を使って
配列を直接制限する。単元条件の添字は変わらず、逆元の候補もそのまま残る。
許容部分では、各保持座標の読み取りと単元の逆元の一意性から正規形と照合する。
-/

open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Restriction

variable {k R S : Type u} [CommRing k] {P : PolynomialDiagramSpec k} {D : Input k}

/-- 構成14.10c の一つの翻訳について、定義8.5 の係数・行列・パラメータを制限する。 -/
def rawCut (C : Selection P) (x : P.RawData R) : C.spec.RawData R :=
  selectedRawData P C.names C.trees C.closed C.sorts C.totals C.quantities C.extra C.units x

/-- 構成14.10c の生記録の制限。翻訳と単元条件の全ての逆元欄を保つ。 -/
def rawSelect (C : Plan D) (x : Raw D R) : Raw (smaller C) R :=
  ⟨x.index, rawCut (C.atIndex x.index) x.data, x.inverse⟩

variable [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- 設定14.9(4) の配列に対する補題。係数代数射は保持する各成分に作用する。 -/
theorem rawCut_change (C : Selection P) (b : R →ₐ[k] S) (x : P.RawData R) :
    rawCut C (x.mapCoefficients b) = (rawCut C x).mapCoefficients b := by
  refine (selectedRawData_eq_of_entries P C.names C.trees C.closed C.sorts C.totals
    C.quantities C.extra C.units (x.mapCoefficients b) ((rawCut C x).mapCoefficients b) ?_).symm
  intro c
  rw [(rawCut C x).mapCoefficients_coordinates, x.mapCoefficients_coordinates]
  exact congrArg b (selectedRawData_entry P C.names C.trees C.closed C.sorts C.totals
    C.quantities C.extra C.units x c)

/-- 構成14.10c の正規形との照合。意味図式から読み戻す各成分は元の保持座標に等しい。 -/
theorem cut_data (C : Selection P) (x : CandidateDiagram P R) :
    (cut C x).data = rawCut C x.data := by
  refine selectedRawData_eq_of_entries P C.names C.trees C.closed C.sorts C.totals
    C.quantities C.extra C.units x.data (cut C x).data ?_
  intro c
  have read := selectedDiagramCoordinateRead_aeval P C.names C.trees C.closed x.toSemantic c
  rw [selectedCoordinate_X, MvPolynomial.aeval_X] at read
  have coords := diagramContextNaturalData_coordinates P C.names C.trees C.closed C.sorts
    C.totals C.quantities C.extra C.units x.toSemantic
  exact (congrFun coords (selectedCoordinateEquiv P C.names C.trees C.closed c)).trans
    (read.trans (congrFun x.toNaturalData_coordinates c.val))

variable (C : Plan D)

/-- 設定14.9(4) の出力型。任意の生記録で宣言制限と係数変更が厳密に可換する。 -/
theorem rawSelect_change (b : R →ₐ[k] S) (x : Raw D R) :
    rawSelect C (rawMap D b x) = rawMap (smaller C) b (rawSelect C x) :=
  congrArg (fun y => (⟨x.index, y, b ∘ x.inverse⟩ : Raw (smaller C) S))
    (rawCut_change (C.atIndex x.index) b x.data)

/-- 構成14.10c の許容記録では、正規形の制限と生記録の制限は逆元も含めて一致する。 -/
theorem normal_select (x : Record D R) :
    ((normal (smaller C) R).symm ((select C R).obj x)).val =
      rawSelect C ((normal D R).symm x).val := by
  rw [select_obj]
  let A := C.atIndex x.1
  exact congrArg₂ (fun y z => (⟨x.1, y, z⟩ : Raw (smaller C) R)) (cut_data A x.2)
    (funext fun i => (diagramContextCandidate_unitInverse _ A.names A.trees A.closed A.sorts
      A.totals A.quantities A.extra A.units x.2 i).symm)

/-- 設定14.9(4) の制限は、定義8.5 の全条件を満たす出力を許容部分に送る。 -/
theorem valid_select {x : Raw D R} (h : valid D x) : valid (smaller C) (rawSelect C x) := by
  let c := normal D R ⟨x, h⟩
  have eq := normal_select C c
  have back : ((normal D R).symm c).val = x :=
    congrArg Subtype.val ((normal D R).symm_apply_apply ⟨x, h⟩)
  rw [back] at eq
  rw [← eq]
  exact ((normal (smaller C) R).symm _).property

end SHIGURE.Transport.Constraint.Restriction
