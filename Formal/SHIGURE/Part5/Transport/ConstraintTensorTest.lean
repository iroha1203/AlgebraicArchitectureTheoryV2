import Formal.SHIGURE.Part5.Transport.ConstraintTensorExample

/-!
# 構成14.10c　同じ次数上限で許される量と許されない量

## Implementation notes

一次と二次の量を同じ入力位置で直接比較し、禁止座標が非零となることと
全係数代数上でテンソル演算を構成できないことを照合する。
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

/-- 一入力に割り当てた指数はその入力位置における次数そのもの。 -/
theorem exponent (n : ℕ) (h : n ≤ 2) : Allowed (slot n h) ↔ n = 1 := by
  let I := InputCoordinate (sig := ActualModelExamples.signature) (fun _ => 1) [SortName.state]
  let ν : I →₀ ℕ := Finsupp.single ⟨⟨SortName.state,.here⟩,0⟩ n
  change OnePerInput ν ↔ n = 1
  constructor
  · intro p
    have a := p ⟨SortName.state,.here⟩
    change ∑ j : Fin 1, ν ⟨⟨SortName.state,.here⟩,j⟩ = 1 at a
    simpa [ν, Fin.sum_univ_one] using a
  · rintro rfl ⟨s,i⟩
    cases i with
    | here =>
      change ∑ j : Fin 1, ν ⟨⟨SortName.state,.here⟩,j⟩ = 1
      simp [ν]
    | there i => nomatch i

/-- 指定した量の係数だけが1である。 -/
theorem entry (n : ℕ) (h : n ≤ 2) (v : bare.shape.Vertex)
    (j : BoundedPrimitiveCoefficientIndex (bare.rank v) (bare.degree v)) :
    (candidate n h).data.coefficients v j = 1 ↔ j = slot n h := by
  classical
  change (if j = slot n h then (1 : ℤ) else 0) = 1 ↔ _
  simp

/-- 一次の量の非零係数はテンソル条件を満たす。 -/
theorem linear : IsTensor (candidate 1 (by decide)).data := by
  classical
  intro v j bad
  have a : j ≠ slot 1 (by decide) := fun e => bad (e.symm ▸ (exponent 1 (by decide)).mpr rfl)
  change (if j = slot 1 (by decide) then (1 : ℤ) else 0) = 0
  exact if_neg a

/-- 同じ次数上限内の二次の量はテンソル条件を満たさない。 -/
theorem quadratic : ¬ IsTensor (candidate 2 le_rfl).data := by
  intro h
  have e := h OmittedLawQuotient.Vertex.point (slot 2 le_rfl)
    (mt (exponent 2 le_rfl).mp (by decide))
  exact zero_ne_one (e.symm.trans ((entry _ _ _ _).mpr rfl))

end Example

end Tensor
end SHIGURE.Transport.Constraint
