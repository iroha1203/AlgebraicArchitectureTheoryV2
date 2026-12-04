import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedSourceRules

/-! # A prescribed identity polynomial retains its sign comparison -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.PrescribedNamedExamples

open CategoryTheory MvPolynomial WrittenDiagram VertexSignatures PolynomialRules

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .privateAt 0
  rank _ := 1
  primitiveCount := 1
  primitiveOwner _ := .privateAt 0
  arity _ := 1
  input _ _ := 0
  output _ := 0
  degree _ := 1
  kind _ := false
  inputAt _ _ h _ := h
  outputAt _ _ h := h
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 0
  source := Fin.elim0
  target := Fin.elim0
  onSort g := g.elim0
  onShared g := g.elim0
  fixedVertex _ := False
  fixedGenerator g := g.elim0
  fixedSource g := g.elim0
  fixedTarget g := g.elim0
  parameterCount := 0

private abbrev c := RingHom.id ℤ

private abbrev variableAt (p : Fin V.primitiveCount) : V.signature.InputCoordinate p := ⟨(0 : Fin 1), (0 : Fin 1)⟩

private abbrev geometry : NamedGeometry V ℤ where
  strict p := p.property.elim
  prescribedCoefficients := ⟨1, fun _ => (0 : Fin 1), fun _ _ => X (variableAt 0)⟩
  referenceValue i := i.1.property.elim
  referenceParameters i := i.1.property.elim
  referenceArrow i := i.1.val.elim0
  native := NativeTyping.Source.empty _ _ _ _
  nativeLawSupported i := i.elim0
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0
  fixedPaths := FixedPaths.empty _ _

private abbrev S : NamedSource V ℤ where
  geometry := geometry
  charts := {
    declared := fun _ _ => False
    read g := g.elim0
    assemble g := g.elim0 }
  replacements := ⟨fun i => i.1.elim0, fun i => i.1.elim0⟩
  coordinates := CoordinateConditions.empty _ _
  namedLawCount := 0
  namedLawVertex := Fin.elim0
  namedLaw i := i.elim0

private def datum : SyntaxData V.signature ℤ where
  primitive f _ := X (variableAt f)
  edge _ := 0
  frame _ := 1
  frameInverse _ := 1
  parameter := Fin.elim0

private theorem noFrame (i : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm i).1.property

private theorem prescribed : S.geometry.prescribedCoefficients.Holds c datum.evaluate := by
  apply (S.geometry.prescribedCoefficients.holds_iff_coefficients c _).mpr
  rw [coefficients_evaluate]
  intro i
  change X (variableAt 0) = MvPolynomial.map c (X (variableAt 0))
  rw [MvPolynomial.map_X]

private theorem datum_admissible : SemanticAdmissible S.presentation c datum.evaluate := by
  apply (S.admissible_iff_sourceStructure c _).mpr
  refine ⟨⟨⟨?_, ?_⟩, ?_, prescribed, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  · exact {
      degree := by
        rw [coefficients_evaluate]
        intro f j ν hν
        apply coeff_eq_zero_of_totalDegree_lt
        change (X (variableAt f) : MvPolynomial (V.signature.InputCoordinate f) ℤ).totalDegree < _
        rw [totalDegree_X]
        exact hν
      equations := ⟨fun i => i.elim0, fun i => i.1.elim0⟩
      preservation := fun i => i.1.elim0
      strict := fun i => i.property.elim
      frames := fun _ _ _ i => (noFrame i).elim
      fixedArrows := fun i => i.1.val.elim0
      referenceAndShared := ⟨fun i => i.1.property.elim, fun i => i.val.1.elim0,
        fun i => (noFrame i.val).elim⟩
      scalar := fun i => i.elim0
      native := NativeTyping.Source.empty_holds c _
      fixedPathSquares := fun i => i.elim0
      localLaws := ⟨fun i => i.elim0, fun i => i.elim0⟩
      parameters := fun i => i.1.elim0 }
  · exact ⟨fun i => i.1.elim0, fun i => i.1.elim0⟩
  · exact ⟨fun i => i.1.property.elim, fun i => i.1.property.elim,
      ⟨fun i => i.1.property.elim, fun i => i.1.property.elim⟩, fun i => i.1.property.elim⟩

private def signLinear (T : Type) [CommRing T] :
    (Fin 1 → T) ≃ₗ[T] (Fin 1 → T) where
  toFun x := -x
  invFun x := -x
  left_inv x := neg_neg x
  right_inv x := neg_neg x
  map_add' x y := neg_add x y
  map_smul' r x := (smul_neg r x).symm

private def signComparison : SemanticComparison datum.evaluate datum.evaluate where
  onCarrier s := signLinear _
  natural := by
    intro _ _ _ _ _ _ f s x
    funext j
    exact map_neg f (x j)
  primitive := by
    intro T _ _ f x
    funext j
    change -(aeval x (X (variableAt f))) = aeval (fun z => -x z) (X (variableAt f))
    simp only [aeval_X]
  edge e := ((Finite.equivFin V.StateIndex).symm e).1.elim0
  frame i := (noFrame i).elim
  fixedSort s := fun h => (h.elim id id).elim
  parameter := rfl

private def point : SemanticObject S.presentation c := ⟨datum.evaluate, datum_admissible⟩

private theorem equalityComparison_apply {A B : SemanticObject S.presentation c} (h : A = B)
    (x : Fin 1 → ℤ) : (eqToHom h : A ⟶ B).onCarrier (0 : Fin 1) x = x := by
  cases h
  rfl

/-- A sign comparison is recovered as an actual rule comparison word of the
source with its prescribed identity polynomial and moving sort. -/
theorem prescribed_identity_has_sign_word :
    ∃ (x : SyntaxGroupoid (PolynomialRules.presentation S.presentation c)) (f : x ⟶ x),
      ((actualEvaluation S.presentation c).map f).onCarrier (0 : Fin 1) (fun _ => 1) (0 : Fin 1) = (-1 : ℤ) := by
  let normal := extractObject S.presentation c point
  let x : SyntaxGroupoid (PolynomialRules.presentation S.presentation c) :=
    ⟨⟨⟨candidateOfWritten S.presentation c (writeRecord S.presentation c normal)⟩⟩⟩
  have e : (actualEvaluation S.presentation c).obj x = point :=
    (eval_written_normal S.presentation c normal).trans (Subtype.ext (evaluate_coefficients point.val))
  let g : point ⟶ point := signComparison
  let m := eqToHom e ≫ g ≫ eqToHom e.symm
  let E := actualEquivalence S.presentation c
  refine ⟨x, E.functor.preimage m, ?_⟩
  change (E.functor.map (E.functor.preimage m)).onCarrier (0 : Fin 1) (fun _ => 1) (0 : Fin 1) = _
  rw [E.functor.map_preimage]
  change ((eqToHom e.symm).onCarrier (0 : Fin 1)
    (g.onCarrier (0 : Fin 1) ((eqToHom e).onCarrier (0 : Fin 1) (fun _ => 1)))) (0 : Fin 1) = _
  simpa only [equalityComparison_apply] using
    (show g.onCarrier (0 : Fin 1) (fun _ => 1) (0 : Fin 1) = (-1 : ℤ) from rfl)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PrescribedNamedExamples
