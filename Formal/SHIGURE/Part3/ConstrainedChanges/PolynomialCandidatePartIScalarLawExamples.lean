import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartITranslationObstruction

/-! # An original scalar Law participates in the genuine translation test

The source declares the closed equation measuring its nullary primitive
as one, once, in the original scalar Law family. Each vertex has its own
rank-one carrier and a chosen coordinate chart. The source constant is
one, the target constant is `b`, and the state matrix is `[b]`. All of
these arrays pass the same original assembly rule. At `b = 0`, the target
model refutes the translated scalar Law, despite primitive preservation.
At `b = 1`, the same translated Law is true on the resulting target model.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.PartIScalarLawExamples

open MvPolynomial WrittenDiagram VertexSignatures
open SHIGURE.SemanticChanges

private abbrev V : VertexSignatures where
  vertexCount := 2
  carrierCount := 2
  sortOwner s := .privateAt s
  rank _ := 1
  primitiveCount := 2
  primitiveOwner p := .privateAt p
  arity _ := 0
  input _ := Fin.elim0
  output p := p
  degree _ := 0
  kind _ := true
  inputAt _ _ _ i := i.elim0
  outputAt _ _ h := h
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 1
  source _ := 0
  target _ := 1
  onSort _ _ := ⟨1, rfl⟩
  onShared _ _ h := h.elim
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0
  coordinateFixed _ := True

private abbrev g : Fin V.generatorCount := 0
private abbrev src : V.SortAt (V.source g) := ⟨0, rfl⟩
private abbrev dst : V.SortAt (V.target g) := ⟨1, rfl⟩
private abbrev sourceOp : V.PrimitiveAt (V.source g) := ⟨0, rfl⟩
private abbrev targetOp : V.PrimitiveAt (V.target g) := ⟨1, rfl⟩
private abbrev c := RingHom.id ℤ

private abbrev ordinary : ScalarLaw V.signature ℤ where
  variableCount := 0
  lawContext := Fin.elim0
  left := .variable (ScalarProbe.primitive (0 : Fin 2)
    (V.coordinate_is_fixed 0 trivial) (fun i => i.elim0) (0 : Fin 1))
  right := .scalar 1

private abbrev L : Declarations V ℤ where
  translation _ := .primitive targetOp (fun i => i.elim0)
  strict i := i.property.elim
  referenceValue i := i.1.property.elim
  referenceArrow i := i.1.property.elim
  vectorLawCount := 0
  vectorLaw := Fin.elim0
  scalarLawCount := 1
  scalarLaw _ := ordinary
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0

private def occurrence : L.ScalarLawAt (V.source g) :=
  ⟨0, fun i => i.elim0, ⟨⟨⟨src, rfl⟩⟩, rfl, fun i => i.elim0⟩, trivial⟩

private def name : (L.partILocalTheory (V.source g)).LawName :=
  L.scalarPartILawName _ occurrence

private def charts : L.PartIChartTranslation g where
  coordinate _ _ j :=
    partIApplyBuiltin (.coordinate dst (V.coordinate_is_fixed 1 trivial) j) (.cons (.var .here) .empty)
  vectorOfCoordinates _ _ :=
    partIApplyBuiltin (.vectorOfCoordinates dst (V.coordinate_is_fixed 1 trivial)) (.cons (.var .here) .empty)

private def datum (b : ℤ) : SyntaxData V.signature ℤ where
  primitive f _ := C (if f = (0 : Fin 2) then 1 else b)
  edge _ _ _ := b
  frame _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  frameInverse _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  parameter := Fin.elim0

private def noFrame (a : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm a).1.property

private theorem datum_degree (b : ℤ) : (datum b).DegreeBounded := by
  intro f j ν hν
  letI : IsEmpty (V.signature.InputCoordinate f) := ⟨fun i => i.1.elim0⟩
  have same : ν = 0 := Subsingleton.elim _ _
  simp [same] at hν

private theorem state_value (b : ℤ) (s : V.SortAt (V.source g))
    {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) (j : Fin 1) :
    ((V.component g s).natural (datum b).evaluate).run x j = algebraMap ℤ T b * x 0 := by
  rw [ComponentAt.natural, retypeLinear_apply]
  change (∑ i : Fin 1, algebraMap ℤ T b * x i) = _
  rw [Fin.sum_univ_one]

private theorem target_square (b : ℤ) (i : V.PreservationIndex) :
    V.TargetSquare i (L.translation i) c (datum b).evaluate := by
  obtain ⟨a, f, hf⟩ := i
  have ha : a = g := Subsingleton.elim _ _
  subst a
  change (0 : Fin 2) = f at hf
  subst f
  intro T _ _ x
  funext j
  let i : V.PreservationIndex := ⟨g, sourceOp⟩
  change ((V.component g (V.sourceOutput i)).natural (datum b).evaluate).run
    (fun j => ((datum b).evaluate.primitive (0 : Fin 2) j).run x) j =
      ((datum b).evaluate.primitive (1 : Fin 2) j).run _
  rw [state_value]
  change algebraMap ℤ T b * aeval x (C (1 : ℤ)) =
    aeval (_ : V.signature.InputCoordinate (1 : Fin 2) → T)
      (C (if (1 : Fin 2) = 0 then 1 else b))
  simp only [if_neg (by decide : (1 : Fin 2) ≠ 0), aeval_C, map_one, mul_one]

private theorem ordinary_holds (b : ℤ) : ordinary.Holds c (datum b).evaluate := by
  intro T _ _ _
  change aeval (_ : V.signature.InputCoordinate (0 : Fin 2) → T) (C (1 : ℤ)) = algebraMap ℤ T 1
  rw [aeval_C]

private theorem admissible (b : ℤ) : SemanticAdmissible L.presentation c (datum b).evaluate := by
  apply (L.semantic_iff c _).mpr
  refine ⟨?_, fun i => i.elim0, fun i => i.elim0⟩
  exact {
    degree := by rw [coefficients_evaluate]; exact datum_degree b
    equations := ⟨fun i => i.elim0, fun i => i.1.elim0⟩
    preservation := target_square b
    strict := fun i => i.property.elim
    frames := fun _ _ _ a => (noFrame a).elim
    fixedArrows := fun i => i.1.property.elim
    referenceAndShared := ⟨fun i => i.1.property.elim, fun i => i.property.elim, fun i => i.property.elim⟩
    scalar := fun _ => ordinary_holds b
    native := NativeTyping.Source.empty_holds c _
    fixedPathSquares := fun i => i.elim0
    localLaws := ⟨fun i => i.elim0, fun i => i.elim0⟩ }

private def candidate (b : ℤ) : SemanticObject L.presentation c :=
  ⟨(datum b).evaluate, admissible b⟩

private def target (b : ℤ) : SHIGURE.Model (L.partILocalTheory (V.target g)) :=
  L.partILocalModel c (candidate b) (V.target g) ℤ

local instance targetPartialEmpty : IsEmpty (L.partILocalTheory (V.target g)).signature.Partial :=
  ⟨fun p => nomatch p⟩

private def lhsOperand :
    V.TargetTerm (V.source g) ℤ (fun i : Fin 0 => i.elim0) src :=
  .primitive sourceOp (fun i => i.elim0)

private def lhs : SHIGURE.Term (V.partISignature (V.source g) ℤ) [] none :=
  partIApplyBuiltin (.coordinate src (V.coordinate_is_fixed 0 trivial) (0 : Fin 1))
    (.cons lhsOperand.toPartI .empty)

private def rhs : SHIGURE.Term (V.partISignature (V.source g) ℤ) [] none :=
  partIApplyBuiltin (.scalarConstant 1) .empty

private theorem writtenLaw :
    (L.partILocalTheory (V.source g)).law name = SHIGURE.Law.equality lhs rhs := by
  have chosen : Classical.choice occurrence.property.2.1.1 =
      (⟨src, rfl⟩ : ScalarLawCompiler.SortOccurrence (V := V) (fun f : Fin V.primitiveCount => f)
        (V.source g) (V.signature.originalSort src.val)) :=
    ScalarLawCompiler.sort_eq (V := V) _ _ _ _
  rw [name, L.law_scalarPartILawName]
  simp only [Declarations.scalarLocalLaw, ScalarLawCompiler.localLaw, LocalScalarLaw.partILaw,
    ScalarLawCompiler.formulaToLocal, ScalarLawCompiler.probeToLocal, ordinary, ScalarProbe.primitive]
  rw [chosen, ScalarLawCompiler.typedToLocal]
  all_goals rfl

private theorem lhs_value (b : ℤ) (e : Assignment (target b).obj.carrier []) :
    ((L.partITranslation g charts).term lhs).totalValue (target b).obj e = b := by
  change aeval (_ : V.signature.InputCoordinate targetOp.val → ℤ)
    (C (if (1 : Fin 2) = 0 then 1 else b)) = b
  simp only [if_neg (by decide : (1 : Fin 2) ≠ 0), aeval_C, Algebra.algebraMap_self_apply]

private theorem rhs_value (b : ℤ) (e : Assignment (target b).obj.carrier []) :
    ((L.partITranslation g charts).term rhs).totalValue (target b).obj e = (1 : ℤ) := by
  change algebraMap ℤ ℤ (1 : ℤ) = 1
  exact map_one _

private theorem translated_eq (b : ℤ) (e : Assignment (target b).obj.carrier []) :
    ((L.partITranslation g charts).formula (SHIGURE.Formula.termEq lhs rhs)).Holds (target b).obj e ↔ b = 1 := by
  let t := L.partITranslation g charts
  let A := (target b).obj
  have equivalent : SHIGURE.Derivation.Equivalent (L.partILocalTheory (V.target g))
      (SHIGURE.Formula.termEq (t.term lhs) (t.term rhs)) (t.formula (SHIGURE.Formula.termEq lhs rhs)) := by
    rw [SHIGURE.Formula.termEq_eq_ex, SHIGURE.Formula.termEq_eq_ex,
      SHIGURE.Translation.formula_ex, SHIGURE.Translation.formula_conj]
    exact (SHIGURE.Derivation.Equivalent.conj
      (t.graph_equivalent lhs) (t.graph_equivalent rhs)).ex
  refine ((equivalent.holds_iff A (target b).property e).symm).trans ?_
  rw [SHIGURE.Formula.holds_termEq]
  constructor
  · rintro ⟨x, hx, hx'⟩
    have a := SHIGURE.Term.evaluates_unique A (t.term lhs) e
      (SHIGURE.Term.evaluates_totalValue A (t.term lhs) e) ((SHIGURE.Term.mem_eval_iff _ _ _ _).mp hx)
    have a' := SHIGURE.Term.evaluates_unique A (t.term rhs) e
      ((SHIGURE.Term.mem_eval_iff _ _ _ _).mp hx') (SHIGURE.Term.evaluates_totalValue A (t.term rhs) e)
    exact (lhs_value b e).symm.trans (a.trans (a'.trans (rhs_value b e)))
  · intro hb
    refine ⟨b, ?_, ?_⟩
    · rw [SHIGURE.Term.mem_eval_iff, ← lhs_value b e]
      exact SHIGURE.Term.evaluates_totalValue A (t.term lhs) e
    · rw [SHIGURE.Term.mem_eval_iff, hb, ← rhs_value b e]
      exact SHIGURE.Term.evaluates_totalValue A (t.term rhs) e

/-- The original scalar Law is present only at its declaring vertex, since
the target does not carry the source's private primitive. -/
theorem original_scalar_law_has_no_target_occurrence : IsEmpty (L.ScalarLawAt (V.target g)) := by
  refine ⟨fun i => ?_⟩
  have owner := i.property.2.1.2.1
  change (1 : Fin 2) = 0 at owner
  exact (by decide : (1 : Fin 2) ≠ 0) owner

/-- Both test choices come from the actual original rule data, before Part I
tests the given fixed translation on target models. -/
theorem actual_scalar_law_candidate (b : ℤ) :
    ∃ e : RuleCandidate (PolynomialRules.data L.presentation c)
      (PolynomialRules.shape V.signature).outputType, e.eval.val = (datum b).evaluate := by
  obtain ⟨e, equal⟩ := PolynomialRules.exists_ruleCandidate L.presentation c (candidate b)
  exact ⟨e, congrArg Subtype.val equal⟩

private theorem writtenOccurrence (b : ℤ)
    (e : Assignment (target b).obj.carrier
      (((L.partILocalTheory (V.source g)).law name).context.map (partISortMap g))) :
    ((L.partITranslation g charts).formula ((L.partILocalTheory (V.source g)).law name).conclusion).Holds
      (target b).obj e ↔ b = 1 := by
  let motive (l : SHIGURE.Law (V.partISignature (V.source g) ℤ)) : Prop :=
    ∀ x : Assignment (target b).obj.carrier (l.context.map (partISortMap g)),
      ((L.partITranslation g charts).formula l.conclusion).Holds (target b).obj x ↔ b = 1
  have proof : motive ((L.partILocalTheory (V.source g)).law name) :=
    Eq.mpr (congrArg motive writtenLaw) (translated_eq b)
  exact proof e

private theorem writtenInput
    (e : Assignment (target 0).obj.carrier
      (((L.partILocalTheory (V.source g)).law name).context.map (partISortMap g))) :
    ((L.partITranslation g charts).formula ((L.partILocalTheory (V.source g)).law name).input).Holds
      (target 0).obj e := by
  let motive (l : SHIGURE.Law (V.partISignature (V.source g) ℤ)) : Prop :=
    ∀ x : Assignment (target 0).obj.carrier (l.context.map (partISortMap g)),
      ((L.partITranslation g charts).formula l.input).Holds (target 0).obj x
  have proof : motive ((L.partILocalTheory (V.source g)).law name) :=
    Eq.mpr (congrArg motive writtenLaw) (fun _ => True.intro)
  exact proof e

/-- The target model with constant one validates the translated original scalar Law. -/
theorem original_scalar_law_positive :
    ((L.partITranslation g charts).formula ((L.partILocalTheory (V.source g)).law name).conclusion).Holds
      (target 1).obj Assignment.empty := by
  exact (writtenOccurrence 1 Assignment.empty).mpr rfl

/-- The actual source Law name refutes this fixed translation at target constant zero. -/
theorem original_scalar_law_obstructs_translation : IsEmpty (L.PartIInterpretationDerivations g charts) := by
  exact L.isEmpty_derivations_of_failed_law g charts (target 0) name Assignment.empty
    (writtenInput Assignment.empty) (fun h => zero_ne_one ((writtenOccurrence 0 Assignment.empty).mp h))

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PartIScalarLawExamples
