import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateWrittenDiagrams
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleNormalization

/-! # The fixed subdiagram equations of Definition 8.5

A fixed subdiagram specifies an arrow between the two reference modules at
the endpoints of each selected generator. The forward trivializations give
the two vertical arrows of its naturality square. The residuals below are
computed from the actual three matrix variables and the specified base-ring
matrix. Their comparison invariance follows by multiplication and cancellation.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram

open CategoryTheory MvPolynomial
open PolynomialDiagramSchema
open scoped BigOperators

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- An identification belonging to a particular carrier of the diagram. -/
abbrev FrameAt (D : DiagramSignature) (s : Fin D.carrierCount) :=
  {a : Fin D.fixedCount // D.fixedCarrier a = s}

/-- A selected generator and its matrix between the independently fixed reference modules. -/
structure FixedArrow (D : DiagramSignature) (k : Type u) where
  edge : Fin D.edgeCount
  source : FrameAt D (D.source edge)
  target : FrameAt D (D.target edge)
  reference : Matrix (Fin (D.rank (D.target edge))) (Fin (D.rank (D.source edge))) k

/-- Name a frame entry in the coordinates of its declared carrier. -/
def FrameAt.coordinate {s : Fin D.carrierCount} (a : FrameAt D s) (i : Fin (D.rank s)) :
    Fin (D.rank (D.fixedCarrier a.val)) := Fin.cast (congrArg D.rank a.property.symm) i

/-- The selected reference frame matrix expressed at its indexed carrier. -/
def FrameAt.matrix {s : Fin D.carrierCount} (a : FrameAt D s) (A : SyntaxData D R) :
    Matrix (Fin (D.rank s)) (Fin (D.rank s)) R :=
  fun i j => A.frame a.val (a.coordinate i) (a.coordinate j)

/-- The selected frame still satisfies the original comparison square after reindexing. -/
theorem FrameAt.comm {s : Fin D.carrierCount} (a : FrameAt D s) {A B : SyntaxData D R}
    (f : SyntaxComparison A B) : a.matrix B * f.matrix s = a.matrix A := by
  obtain ⟨a, rfl⟩ := a
  exact f.frame a

/-- The actual fixed-subdiagram condition on candidate coefficient data. -/
def FixedArrow.Holds (a : FixedArrow D k) (c : k →+* R) (A : SyntaxData D R) : Prop :=
  a.target.matrix A * A.edge a.edge = a.reference.map c * a.source.matrix A

/-- Each residual is computed from the coordinates of the written square. -/
def FixedArrow.residual (a : FixedArrow D k) (i : Fin (D.rank (D.target a.edge)))
    (j : Fin (D.rank (D.source a.edge))) : MvPolynomial D.Slot k :=
  (∑ l, X (.frame a.target.val (a.target.coordinate i) (a.target.coordinate l)) *
    X (.edge a.edge l j)) -
    ∑ l, C (a.reference i l) * X (.frame a.source.val (a.source.coordinate l) (a.source.coordinate j))

/-- Reading the generated residuals is equivalent to commutativity for the original fixed arrow. -/
theorem FixedArrow.residual_iff (a : FixedArrow D k) (c : k →+* R) (A : SyntaxData D R) :
    (∀ i j, MvPolynomial.eval₂ c A.slot (a.residual i j) = 0) ↔ a.Holds c A := by
  have entry (i j) :
      MvPolynomial.eval₂ c A.slot (a.residual i j) = 0 ↔
      (a.target.matrix A * A.edge a.edge) i j = (a.reference.map c * a.source.matrix A) i j := by
    simp [FixedArrow.residual, FrameAt.matrix, Matrix.mul_apply, Matrix.map_apply, SyntaxData.slot]
    exact sub_eq_zero
  exact ⟨fun h => Matrix.ext (fun i j => (entry i j).mp (h i j)),
    fun h i j => (entry i j).mpr (congrFun (congrFun h i) j)⟩

/-- The fixed diagram squares transport without assuming invariance of any of their residuals. -/
theorem FixedArrow.holds_of_comparison (a : FixedArrow D k) (c : k →+* R)
    {A B : SyntaxData D R} (f : SyntaxComparison A B) (h : a.Holds c A) : a.Holds c B := by
  have square :
      (a.target.matrix B * B.edge a.edge) * f.matrix (D.source a.edge) =
        (a.reference.map c * a.source.matrix B) * f.matrix (D.source a.edge) := by
    rw [Matrix.mul_assoc, ← f.edge, ← Matrix.mul_assoc, a.target.comm f, h,
      Matrix.mul_assoc, a.source.comm f]
  have cancel := congrArg (fun M => M * f.inverse (D.source a.edge)) square
  simpa only [Matrix.mul_assoc, f.inverse_right, Matrix.mul_one] using cancel

/-- A finite family of reference-arrow squares with their named source and target frames. -/
structure FixedDiagram (D : DiagramSignature) (k : Type u) where
  count : ℕ
  arrow : Fin count → FixedArrow D k

namespace FixedDiagram
variable (F : FixedDiagram D k)

/-- One scalar equation for each matrix entry of every specified square. -/
abbrev Slot := Σ i : Fin F.count,
  Fin (D.rank (D.target (F.arrow i).edge)) × Fin (D.rank (D.source (F.arrow i).edge))

/-- Append the calculated equations to the written schemata. Storing them in
the scalar array allows the same generator to handle non-square reference arrows. -/
def append (L : Display D k) : PolynomialDiagramSchema D k :=
  { L.schema with
    additionalCount := L.additionalCount + Fintype.card F.Slot
    additional := Fin.addCases L.additional (fun n =>
      let i := (Fintype.equivFin F.Slot).symm n
      (F.arrow i.1).residual i.2.1 i.2.2) }

/-- The numeric tests of the augmented presentation are precisely the original
additional conditions together with every actual fixed square. -/
theorem additional_iff (L : Display D k) (v : FixedValues D k) (c : k →+* R) (A : SyntaxData D R) :
    AdditionalAdmissible ((F.append L).generatedPresentation v) c A ↔
      AdditionalAdmissible (L.schema.generatedPresentation v) c A ∧ ∀ i, (F.arrow i).Holds c A := by
  let ρ := Fintype.equivFin F.Slot
  constructor
  · rintro ⟨h, hu⟩
    refine ⟨⟨fun i => ?_, hu⟩, fun i => ((F.arrow i).residual_iff c A).mp ?_⟩
    · simpa only [append, Display.schema, generatedPresentation, Fin.addCases_left] using
        h (Fin.castAdd (Fintype.card F.Slot) i)
    · intro a b
      let z : F.Slot := ⟨i, a, b⟩
      let residual (slot : F.Slot) := (F.arrow slot.1).residual slot.2.1 slot.2.2
      have read : MvPolynomial.eval₂ c A.slot (residual (ρ.symm (ρ z))) = 0 := by
        simpa only [append, generatedPresentation, Fin.addCases_right] using
          h (Fin.natAdd L.additionalCount (ρ z))
      rw [ρ.symm_apply_apply z] at read
      exact read
  · rintro ⟨⟨h, hu⟩, hs⟩
    refine ⟨?_, hu⟩
    apply Fin.addCases
    · intro i
      simpa only [append, generatedPresentation, Fin.addCases_left] using h i
    · intro n
      let z := ρ.symm n
      simpa only [append, generatedPresentation, Fin.addCases_right] using
        ((F.arrow z.1).residual_iff c A).mpr (hs z.1) z.2.1 z.2.2

/-- Definition 8.5 assumes the user's additional constraints invariant precisely
on records realizing the specified fixed data, including the written reference arrows. -/
def AdditionalInvariant (L : Display D k) (v : FixedValues D k) (c : k →+* R) : Prop :=
  ∀ (A B : SyntaxData D R),
    SyntaxStructurallyAdmissible (L.schema.generatedPresentation v) c A →
    SyntaxStructurallyAdmissible (L.schema.generatedPresentation v) c B →
    (∀ i, (F.arrow i).Holds c A) → (∀ i, (F.arrow i).Holds c B) →
    SyntaxComparison A B →
    (AdditionalAdmissible (L.schema.generatedPresentation v) c A ↔
      AdditionalAdmissible (L.schema.generatedPresentation v) c B)

/-- Appending fixed-square residuals preserves the existing structural equations. -/
private theorem original_structural (L : Display D k) (v : FixedValues D k) (c : k →+* R)
    (A : SyntaxData D R)
    (h : SyntaxStructurallyAdmissible ((F.append L).generatedPresentation v) c A) :
    SyntaxStructurallyAdmissible (L.schema.generatedPresentation v) c A := by
  have equation (i : L.schema.EquationIndex) :
      (F.append L).equationAt v i = L.schema.equationAt v i := by
    rcases i with ⟨l, j⟩ | ⟨f, j⟩ <;> rfl
  refine ⟨h.1, fun n => ?_, h.2.2⟩
  let i := (Finite.equivFin L.schema.EquationIndex).symm n
  let holds (e : ScalarEquation D k) : Prop :=
    ∀ ν, MvPolynomial.coeff ν (A.expand c e.lhs - A.expand c e.rhs) = 0
  have h' : holds ((F.append L).equationAt v i) := h.2.1 n
  exact Eq.mp (congrArg holds (equation i)) h'

/-- No additional hypothesis is required for the comparison invariance of fixed subdiagrams. -/
theorem additional_invariant (L : Display D k) (v : FixedValues D k) (c : k →+* R)
    (extra : F.AdditionalInvariant L v c) :
    AdditionalComparisonInvariant ((F.append L).generatedPresentation v) c := by
  intro A B ha hb f
  have ha' := F.original_structural L v c A ha
  have hb' := F.original_structural L v c B hb
  rw [F.additional_iff, F.additional_iff]
  constructor
  · rintro ⟨h, hA⟩
    have hB i := (F.arrow i).holds_of_comparison c f (hA i)
    exact ⟨(extra A B ha' hb' hA hB f).mp h, hB⟩
  · rintro ⟨h, hB⟩
    have hA i := (F.arrow i).holds_of_comparison c f.symm (hB i)
    exact ⟨(extra A B ha' hb' hA hB f).mpr h, hA⟩

/-- Full fixed-translation specialization of the original RuleData/RulePresentation evaluator.
The inputs are the original typed display, its fixed values and fixed diagram,
and precisely the invariance stated for its additional constraints. -/
theorem evaluation (L : Display D k) (v : FixedValues D k) (c : k →+* R)
    (extra : F.AdditionalInvariant L v c) :
    ComparisonInvariant (PolynomialRules.data ((F.append L).generatedPresentation v) c)
        (PolynomialRules.predicates ((F.append L).generatedPresentation v) c) ∧
      (PolynomialRules.ruleEvaluation ((F.append L).generatedPresentation v) c).IsEquivalence :=
  PolynomialRules.generated_ruleEvaluation (c := c) (F.append L) v (F.additional_invariant L v c extra)

end FixedDiagram
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
