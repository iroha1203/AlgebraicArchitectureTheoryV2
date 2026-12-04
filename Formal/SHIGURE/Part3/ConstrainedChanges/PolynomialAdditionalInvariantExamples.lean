import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexEvaluation

/-! # A coordinate equation can fail comparison invariance in the declared presentation

One private rank-one carrier has one private nullary operation. The sign change
is a genuine comparison between the constants one and minus one. Both records
meet the structural conditions, so invariance of an extra equation fixing the
chosen coordinate would identify its distinct truth values. An equation on a
retained parameter supplies the positive witness on the same signature.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.AdditionalInvariantExamples

open CategoryTheory MvPolynomial WrittenDiagram
open VertexSignatures

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .privateAt 0
  rank _ := 1
  primitiveCount := 1
  primitiveOwner _ := .privateAt 0
  arity _ := 0
  input _ := Fin.elim0
  output _ := 0
  degree _ := 0
  kind _ := false
  inputAt _ _ _ := Fin.elim0
  outputAt _ _ h := h
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 0
  source := Fin.elim0
  target := Fin.elim0
  onSort g := g.elim0
  onShared g := g.elim0
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource g := g.elim0
  fixedTarget g := g.elim0
  parameterCount := 1

private abbrev c := RingHom.id ℤ

private def noFrame (a : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm a).1.property

private def datum (a : ℤ) : SyntaxData V.signature ℤ where
  primitive _ _ := C a
  edge _ := 0
  frame f := (noFrame f).elim
  frameInverse f := (noFrame f).elim
  parameter _ := 0

private theorem degreeBounded (a : ℤ) : (datum a).DegreeBounded := by
  intro f j ν hν
  haveI : IsEmpty (V.signature.InputCoordinate f) := ⟨fun z => z.1.elim0⟩
  have same : ν = 0 := Subsingleton.elim _ _
  simp [same] at hν

private abbrev declarations (extra : MvPolynomial V.signature.Slot ℤ) : V.Declarations ℤ where
  translation i := i.1.elim0
  parameterTranslation i := i.1.elim0
  strict p := p.property.elim
  referenceValue i := i.1.property.elim
  referenceArrow i := i.1.val.elim0
  vectorLawCount := 0
  vectorLaw := Fin.elim0
  scalarLawCount := 0
  scalarLaw := Fin.elim0
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 1
  additional _ := extra
  unitCount := 0
  units := Fin.elim0

private theorem structureHolds (extra : MvPolynomial V.signature.Slot ℤ) (a : ℤ) :
    (declarations extra).StructureHolds c (datum a).evaluate := by
  constructor
  case degree =>
    rw [coefficients_evaluate]
    exact degreeBounded a
  case equations => exact ⟨fun i => i.elim0, fun i => i.1.elim0⟩
  case preservation => exact fun i => i.1.elim0
  case strict => exact fun p => p.property.elim
  case frames => exact fun _ _ _ f _ => (noFrame f).elim
  case fixedArrows => exact fun i => i.1.val.elim0
  case referenceAndShared =>
    exact ⟨fun i => i.1.property.elim, fun i => i.val.1.elim0, fun f => (noFrame f.val).elim⟩
  case scalar => exact fun i => i.elim0
  case native => exact NativeTyping.Source.empty_holds c _
  case fixedPathSquares => exact fun i => i.elim0
  case localLaws => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  case parameters => exact fun i => i.1.elim0

private def rawObject (a : ℤ) : SemanticObject (rawPresentation V.signature ℤ) c :=
  ⟨(datum a).evaluate, by
    refine ⟨?_, fun _ _ _ i => i.elim0, fun _ _ _ f _ => (noFrame f).elim, fun i => i.elim0, fun i => i.elim0⟩
    rw [coefficients_evaluate]
    exact degreeBounded a⟩

private def signMatrix : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => -1

private theorem signMatrix_mul_self : signMatrix * signMatrix = 1 := by
  funext i j
  have same : i = j := Subsingleton.elim _ _
  subst j
  simp only [Matrix.mul_apply, Fin.sum_univ_one, signMatrix, Matrix.one_apply_eq, neg_mul_neg, one_mul]

private def signComparison (a : ℤ) : SyntaxComparison (datum a) (datum (-a)) where
  matrix _ := signMatrix
  inverse _ := signMatrix
  inverse_left _ := signMatrix_mul_self
  inverse_right _ := signMatrix_mul_self
  primitive f := by
    funext j
    change (∑ _ : Fin 1, (C (-1) * C a : MvPolynomial (V.signature.InputCoordinate f) ℤ)) = _
    calc
      _ = C (-a) := by rw [Fin.sum_univ_one, ← map_mul, neg_one_mul]
      _ = _ := by simp only [datum, aeval_C, MvPolynomial.algebraMap_eq]
  edge e := ((Finite.equivFin V.StateIndex).symm e).1.elim0
  frame f := (noFrame f).elim
  fixedSort _ h := by
    simp [VertexSignatures.signature, V, Ownership.Shared] at h
  parameter := rfl

private def sign : rawObject 1 ⟶ rawObject (-1) := (signComparison 1).evaluate

private def constantSlot : V.signature.Slot :=
  .coefficient (0 : Fin 1) (0 : Fin 1) ⟨0, by simp⟩

private abbrev coordinateEquation : MvPolynomial V.signature.Slot ℤ := X constantSlot - C 1

private theorem coordinate_iff (a : ℤ) :
    (declarations coordinateEquation).Additional c (datum a).evaluate ↔ a = 1 := by
  have value : eval₂ c (datum a).evaluate.coefficients.slot coordinateEquation = a - 1 := by
    rw [coefficients_evaluate, eval₂_sub, eval₂_X, eval₂_C]
    change coeff (0 : V.signature.InputCoordinate (0 : Fin 1) →₀ ℕ) (C a) - 1 = a - 1
    rw [coeff_zero_C]
  constructor
  · intro h
    have h₀ := h.1 (0 : Fin 1)
    change eval₂ c (datum a).evaluate.coefficients.slot coordinateEquation = 0 at h₀
    rw [value] at h₀
    exact sub_eq_zero.mp h₀
  · intro h
    refine ⟨fun i => ?_, fun i => i.elim0⟩
    change eval₂ c (datum a).evaluate.coefficients.slot coordinateEquation = 0
    rw [value, h, sub_self]

/-- A sign comparison exchanges a satisfying and a failing candidate of the
same declared presentation, although both satisfy all structural conditions. -/
theorem coordinate_condition_not_invariant : ¬ (declarations coordinateEquation).AdditionalInvariant c := by
  intro invariant
  have accepted := (coordinate_iff 1).mpr rfl
  have transported := (invariant (rawObject 1) (rawObject (-1))
    (structureHolds coordinateEquation 1) (structureHolds coordinateEquation (-1)) sign).mp accepted
  exact (by decide : (-1 : ℤ) ≠ 1) ((coordinate_iff (-1)).mp transported)

/-- The same generated presentation accepts constant one and rejects minus one. -/
theorem coordinate_accepts_one_rejects_neg_one :
    SemanticAdmissible (declarations coordinateEquation).presentation c (datum 1).evaluate ∧
    ¬ SemanticAdmissible (declarations coordinateEquation).presentation c (datum (-1)).evaluate := by
  refine ⟨((declarations coordinateEquation).semantic_iff c _).mpr
    ⟨structureHolds coordinateEquation 1, (coordinate_iff 1).mpr rfl⟩, ?_⟩
  intro h
  exact (by decide : (-1 : ℤ) ≠ 1)
    ((coordinate_iff (-1)).mp (((declarations coordinateEquation).semantic_iff c _).mp h).2)

private abbrev parameterEquation : MvPolynomial V.signature.Slot ℤ := X (.parameter (0 : Fin 1))

private theorem parameter_iff (A : SemanticData V.signature ℤ) :
    (declarations parameterEquation).Additional c A ↔ A.parameter (0 : Fin 1) = 0 := by
  have read : eval₂ c A.coefficients.slot parameterEquation = A.parameter (0 : Fin 1) :=
    (eval₂_X c A.coefficients.slot (.parameter (0 : Fin 1))).trans rfl
  constructor
  · intro h
    have h₀ := h.1 (0 : Fin 1)
    change eval₂ c A.coefficients.slot parameterEquation = 0 at h₀
    rwa [read] at h₀
  · intro h
    refine ⟨fun i => ?_, fun i => i.elim0⟩
    change eval₂ c A.coefficients.slot parameterEquation = 0
    rwa [read]

/-- In contrast to a carrier coordinate, a retained parameter satisfies the
same outer comparison-invariance predicate under every comparison. -/
theorem parameter_condition_invariant : (declarations parameterEquation).AdditionalInvariant c := by
  intro A B _ _ g
  rw [parameter_iff, parameter_iff, g.parameter]

end SHIGURE.ConstrainedChanges.PolynomialCandidates.AdditionalInvariantExamples
