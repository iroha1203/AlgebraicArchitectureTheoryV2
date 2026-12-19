import Formal.SHIGURE.Part5.Transport.ConstraintTensorModel
import Formal.SHIGURE.Part5.Transport.ConstraintTest
import Formal.SHIGURE.Part5.Transport.IntertwiningCollapse

/-!
# 構成14.10c　多重線形条件の正例と負例を同じ係数表示で作る

## Implementation notes

第7章の状態・パラメータ・観測の型と次数上限を使う。一入力の量に一次または二次の項を置き、
両者が第8章の許容記録であることを確認してから多重線形性を判定する。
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
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open PolynomialIndexedNativeComparisons
namespace Tensor
open GeneralQuadraticExamples WholeDiagramNormalFormExamples ActualModelExamples BoundedPrimitiveBasicExamples
namespace Example

/-- 同じ署名に対し一入力の量の係数を独立に変えることのできる一頂点表示。 -/
def bare : PolynomialDiagramSpec ℤ where
  shape := OmittedLawQuotient.shape
  signature _ := ActualModelExamples.signature
  sortFinite _ := quadraticSpec.sortFinite ()
  totalFinite _ := quadraticSpec.totalFinite ()
  quantityFinite _ := inferInstanceAs (Finite Unit)
  relationEmpty _ := inferInstanceAs (IsEmpty Empty)
  partialEmpty _ := inferInstanceAs (IsEmpty Empty)
  LawName _ := Empty
  lawFinite _ := inferInstance
  equation _ l := nomatch l
  rank _ _ := 1
  degree _ := quadraticBounds
  interpretation e := nomatch e.2.2
  relationTyping r := nomatch r
  sharedSorts e := nomatch e.2.2
  sharedRanks e := nomatch e.2.2
  FixedBlock := Empty
  fixedBlockFinite := inferInstance
  fixedVertex b := nomatch b
  fixedSignature b := nomatch b
  fixedNames b := nomatch b
  fixedRank b := nomatch b
  fixedRanks b := nomatch b
  fixedData b := nomatch b
  InverseName := Empty
  inverseFinite := inferInstance
  inverseMark b := nomatch b
  Parameter := Unit
  parameterFinite := inferInstance
  parameterVertex _ := OmittedLawQuotient.Vertex.point
  parameterSort _ := .state
  EquationName := Empty
  equationFinite := inferInstance
  UnitName := Unit
  unitFinite := inferInstance
  extraEquation n := nomatch n
  unitValue _ := 1

/-- 一入力の唯一の成分に指数を載せた量の有界座標。 -/
def slot (n : ℕ) (h : n ≤ 2) :
    BoundedPrimitiveCoefficientIndex (sig := ActualModelExamples.signature) (fun _ => 1)
      quadraticBounds :=
  .inr ⟨(),0,⟨Finsupp.single ⟨⟨SortName.state,.here⟩,0⟩ n, by
    rw [Finsupp.sum_single_index (by rfl)]
    exact h⟩⟩

/-- 上限内の量の座標を一つだけ立て、単元1と保持パラメータも記録する。 -/
def candidate (n : ℕ) (h : n ≤ 2) : CandidateDiagram bare ℤ := by
  classical
  exact {
    data := {
      coefficients := fun _ j => if j = slot n h then 1 else 0
      matrices := fun e => nomatch e.2.2
      parameters := fun _ _ => 1 }
    laws _ l := nomatch l
    total e := nomatch e.2.2
    quantity e := nomatch e.2.2
    shared e := nomatch e.2.2
    relations r := nomatch r
    fixed f := nomatch f
    equations i := nomatch i
    unitInverse _ := 1
    unitEquation i := by
      change (1 : ℤ) * MvPolynomial.aeval _ (1 : MvPolynomial bare.Coordinate ℤ) = 1
      rw [map_one,mul_one] }

end Example

end Tensor
end SHIGURE.Transport.Constraint
