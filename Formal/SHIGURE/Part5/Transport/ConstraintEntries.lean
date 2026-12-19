import Formal.SHIGURE.Part5.Transport.ConstraintInput

/-!
# 構成14.10c　添字付き係数記録の輸送

## Implementation notes

型とパラメータには第8章の原始規則写像を適用する。組立前の全残差と
単元方程式の検査を、そのまま輸送後の候補の構成に用いる。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
variable [Algebra k R] [Algebra k S] [Algebra k U] (D : Input k)

/-- 行列・係数・パラメータに環射を作用させる規則の写像。 -/
def change (b : R →ₐ[k] S) : RuleMap (data D R) (data D S) :=
  indexedDiagramCoefficientRuleMap D.spec R b

/-- 添字を保ち、組立済みの各成分を環射で送る。 -/
theorem change_record (b : R →ₐ[k] S) (x : IndexedDiagramCandidate D.spec R) :
    (change D b).onData none x =
      (⟨x.1,x.2.mapCoefficients b⟩ : IndexedDiagramCandidate D.spec S) := rfl

/-- 保持パラメータと全行列を含む有限座標の成分式。 -/
theorem change_coordinate (b : R →ₐ[k] S) (x : IndexedDiagramCandidate D.spec R)
    (i : (D.spec x.1).Coordinate) :
    (x.2.mapCoefficients b).data.coordinates i = b (x.2.data.coordinates i) :=
  congrFun (x.2.data.mapCoefficients_coordinates b) i

/-- 組立前に検査した同じ係数配列を移し、全条件の保存から記録を得る。 -/
def assemble (b : R →ₐ[k] S) (i : D.Index)
    (x : (s : DiagramAssemblySlot (D.spec i)) →
      diagramRuleData (D.spec i) R (diagramAssemblyType (D.spec i) s))
    (h : DiagramAssemblyDefined (D.spec i) x) : Record D S :=
  (⟨i,diagramAssemblyCandidate (D.spec i) (diagramCoefficientInputs b x)
    (diagramAssemblyDefined_coefficientInputs b x h)⟩ : IndexedDiagramCandidate D.spec S)

/-- 規則の解釈で組み立ててから環射を施す経路との一致。 -/
theorem assemble_eq (b : R →ₐ[k] S) (i : D.Index)
    (x : (s : DiagramAssemblySlot (D.spec i)) →
      diagramRuleData (D.spec i) R (diagramAssemblyType (D.spec i) s))
    (h : DiagramAssemblyDefined (D.spec i) x) :
    assemble D b i x h = (change D b).onData none
      (⟨i,diagramAssemblyCandidate (D.spec i) x h⟩ : IndexedDiagramCandidate D.spec R) := by
  refine congrArg (fun c => (⟨i,c⟩ : IndexedDiagramCandidate D.spec S)) ?_
  exact CandidateDiagram.eq_of_data_inverse_eq
    (diagramAssemblyRaw_coefficientInputs b x) (diagramAssemblyInverse_coefficientInputs b x)

end SHIGURE.Transport.Constraint
