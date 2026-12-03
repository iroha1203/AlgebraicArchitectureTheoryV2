import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexEvaluation

/-! # A fixed nullary primitive with a freely varying neighbor

Both primitives belong to the same private vertex. The fixed partial signature
selects the first primitive and its sole output coordinate chart. The vertex
itself has no fixed reference frame.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.SelectiveFixedExamples

open CategoryTheory MvPolynomial WrittenDiagram
open VertexSignatures

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .privateAt 0
  rank _ := 1
  primitiveCount := 2
  primitiveOwner _ := .privateAt 0
  arity _ := 0
  input _ := Fin.elim0
  output _ := 0
  degree _ := 0
  kind _ := false
  inputAt _ _ _ i := i.elim0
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
  coordinateFixed _ := True
  fixedPrimitives := ⟨fun p => p = 0, fun _ _ => ⟨fun i => i.elim0, Or.inr trivial⟩⟩

private abbrev L : V.Declarations ℤ where
  translation i := i.1.elim0
  strict _ _ := 1
  referenceValue i := i.1.property.elim
  referenceArrow i := i.1.val.elim0
  vectorLawCount := 0
  vectorLaw := Fin.elim0
  scalarLawCount := 0
  scalarLaw := Fin.elim0
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0

private abbrev c := RingHom.id ℤ

private def datum (a b : ℤ) : SyntaxData V.signature ℤ where
  primitive (f : Fin 2) _ := C (if f = (0 : Fin 2) then a else b)
  edge _ _ _ := 0
  frame _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  frameInverse _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  parameter := Fin.elim0

private theorem fixed_iff (a b : ℤ) :
    (∀ f j, (datum a b).evaluate.coefficients.primitive f.val j = MvPolynomial.map c (L.strict f j)) ↔
      a = 1 := by
  rw [coefficients_evaluate]
  constructor
  · intro h
    have hf := h ⟨(0 : Fin 2), rfl⟩ (0 : Fin 1)
    let I := V.signature.InputCoordinate (0 : Fin 2)
    change (C (if (0 : Fin 2) = 0 then a else b) : MvPolynomial I ℤ) = map c 1 at hf
    have h0 : (C a : MvPolynomial I ℤ) = C 1 := by
      simpa only [if_pos (rfl : (0 : Fin 2) = 0), map_one] using hf
    exact C_injective I ℤ h0
  · intro h f j
    have hf : f.val = (0 : Fin 2) := f.property
    change (C (if f.val = (0 : Fin 2) then a else b) :
      MvPolynomial (V.signature.InputCoordinate f.val) ℤ) = map c 1
    simp only [if_pos hf, h, map_one]

/-- The genuine assembly presentation fixes just the chosen primitive. Changing
the second constant has no effect on admissibility. -/
theorem selective_primitive_iff (a b : ℤ) :
    SemanticAdmissible L.presentation c (datum a b).evaluate ↔ a = 1 := by
  rw [L.semantic_iff]
  constructor
  · exact fun h => (fixed_iff a b).mp h.1.strict
  · intro h
    refine ⟨?_, fun i => i.elim0, fun i => i.elim0⟩
    exact {
      degree := by
        rw [coefficients_evaluate]
        intro f j ν hν
        letI : IsEmpty (V.signature.InputCoordinate f) := ⟨fun i => i.1.elim0⟩
        have equal : ν = 0 := Subsingleton.elim _ _
        simp [equal] at hν
      equations := ⟨fun i => i.elim0, fun i => i.1.elim0⟩
      preservation := fun i => i.1.elim0
      strict := (fixed_iff a b).mpr h
      frames := fun _ _ _ i => ((Finite.equivFin V.FrameIndex).symm i).1.property.elim
      fixedArrows := fun i => i.1.val.elim0
      referenceAndShared := ⟨fun i => i.1.property.elim, fun i => i.val.1.elim0,
        fun i => ((Finite.equivFin V.FrameIndex).symm i.val).1.property.elim⟩
      scalar := fun i => i.elim0
      native := NativeTyping.Source.empty_holds c _
      fixedPathSquares := fun i => i.elim0
      localLaws := ⟨fun i => i.elim0, fun i => i.elim0⟩ }

/-- Two different values of the unselected primitive are accepted while changing
the chosen primitive to minus one is rejected. -/
theorem chosen_constant_selective :
    SemanticAdmissible L.presentation c (datum 1 0).evaluate ∧
    SemanticAdmissible L.presentation c (datum 1 2).evaluate ∧
    ¬ SemanticAdmissible L.presentation c (datum (-1) 0).evaluate :=
  ⟨(selective_primitive_iff _ _).2 rfl, (selective_primitive_iff _ _).2 rfl,
    fun h => (by decide : (-1 : ℤ) ≠ 1) ((selective_primitive_iff _ _).1 h)⟩

/-- All comparisons in the generated signature are the identity on the chosen
chart, independent of which declarations or vertices share its carrier. -/
theorem selective_comparison_identity (a b a' b' : ℤ)
    (g : SyntaxComparison (datum a b) (datum a' b')) :
    g.matrix (0 : Fin V.carrierCount) = 1 :=
  g.fixedSort (0 : Fin 1) (V.coordinate_is_fixed (0 : Fin 1) trivial)

/-- The unwanted sign change is excluded by the original chart selection. -/
theorem selective_sign_comparison_rejected (a b a' b' : ℤ)
    (g : SyntaxComparison (datum a b) (datum a' b')) :
    g.matrix (0 : Fin V.carrierCount) ≠ -(1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  intro h
  have e := (selective_comparison_identity a b a' b' g).symm.trans h
  have coordinate := congrFun (congrFun e (0 : Fin 1)) (0 : Fin 1)
  simp at coordinate

end SHIGURE.ConstrainedChanges.PolynomialCandidates.SelectiveFixedExamples
