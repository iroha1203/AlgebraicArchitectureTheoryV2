import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedData
import Formal.SHIGURE.Part5.Transport.IntertwiningWitness

/-!
# 構成14.10c　宣言を制限したときの逆元欄

## Implementation notes

第8章の非許容な係数配列でも、単元条件を支える宣言を残せば各積の値が等しい。
Law を除く制限でも、各特殊化で逆元が正しいかどうかの判定は不変になる。
-/

open SHIGURE.ConstrainedChanges SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
open SHIGURE.SemanticChanges SHIGURE.SemanticChanges.SetTheory
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.PolynomialRealizations
open SHIGURE MvPolynomial
open DeclarationContext

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Intertwining

variable {k R : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (trees : DiagramPathTrees P)
    (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
    (fs : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
      (U (P.fixedVertex f)).declarations)
    (ft : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
      (U (P.fixedVertex f)).declarations)
    (fq : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
      (U (P.fixedVertex f)).declarations)
    (es : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    (us : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    (x : P.RawData R)

local notation "Qctx" => supportedDiagramSpec P U trees closed fs ft fq es us

variable [CommRing R] [Algebra k R] {S : Type u} [CommRing S] [Algebra k S]

/-- 構成7.5 の支持を持つ宣言制限の前後で、各特殊化における逆元の式が一致する。 -/
theorem unit_restriction (t : P.UnitName → R) (b : R →ₐ[k] S) :
    units (rawMap (single Qctx) b ⟨⟨PUnit.unit⟩,
        selectedRawData P U trees closed fs ft fq es us x,t⟩) ↔
      units (rawMap (single P) b ⟨⟨PUnit.unit⟩,x,t⟩) := by
  let y := selectedRawData P U trees closed fs ft fq es us x
  change (∀ i : P.UnitName, b (t i) * aeval (y.mapCoefficients b).coordinates
    ((Qctx).unitValue i) = 1) ↔ ∀ i : P.UnitName, b (t i) *
      aeval (x.mapCoefficients b).coordinates (P.unitValue i) = 1
  apply forall_congr'
  intro i
  rw [y.mapCoefficients_aeval, x.mapCoefficients_aeval]
  have h : aeval y.coordinates ((Qctx).unitValue i) = aeval x.coordinates (P.unitValue i) :=
    selectedRawData_aeval P U trees closed fs ft fq es us x (P.unitValue i) (us i)
  rw [h]

end SHIGURE.Transport.Constraint.Intertwining
