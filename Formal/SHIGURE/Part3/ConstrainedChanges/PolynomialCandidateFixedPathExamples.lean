import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexEvaluation

/-! # Fix the composite of a two-arrow chain

The fixed reference arrow is the composite from vertex 0 to vertex 2.
The intermediate carrier and the two original state components remain
ordinary variables of the same assembly presentation.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.FixedPathExamples

open CategoryTheory WrittenDiagram
open SHIGURE.SemanticChanges
open VertexSignatures

private abbrev V : VertexSignatures where
  vertexCount := 3
  carrierCount := 3
  sortOwner s := .privateAt s
  rank _ := 1
  primitiveCount := 0
  primitiveOwner := Fin.elim0
  arity := Fin.elim0
  input p := p.elim0
  output := Fin.elim0
  degree := Fin.elim0
  kind := Fin.elim0
  inputAt _ p := p.elim0
  outputAt _ p := p.elim0
  sharedInput p := p.elim0
  sharedOutput p := p.elim0
  generatorCount := 2
  source g := g.castSucc
  target g := g.succ
  onSort g _ := ⟨g.succ, rfl⟩
  onShared _ _ h := h.elim
  fixedVertex v := v = 0 ∨ v = 2
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0

private abbrev firstStep : V.Word (0 : Fin 3) (V.source (1 : Fin 2)) :=
  @Word.snoc V (0 : Fin 3) (0 : Fin 2) (@Word.nil V (0 : Fin 3))

private abbrev composite : V.Word (0 : Fin 3) (2 : Fin 3) :=
  @Word.snoc V (0 : Fin 3) (1 : Fin 2) firstStep

private abbrev fixed : V.FixedPaths ℤ where
  count := 1
  path _ := ⟨⟨0, Or.inl rfl⟩, ⟨2, Or.inr rfl⟩, composite⟩
  reference _ _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)

private abbrev L : V.Declarations ℤ where
  translation i := i.2.val.elim0
  strict p := p.val.elim0
  referenceValue i := i.2.val.elim0
  referenceArrow i := i.1.property.elim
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
  fixedPaths := fixed

private abbrev c := RingHom.id ℤ

private def datum (a b : ℤ) : SyntaxData V.signature ℤ where
  primitive p := p.elim0
  edge e _ _ := if ((Finite.equivFin V.StateIndex).symm e).1 = (0 : Fin 2) then a else b
  frame _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  frameInverse _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  parameter := Fin.elim0

private theorem rankOne (M : Matrix (Fin 1) (Fin 1) ℤ)
    {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) (j : Fin 1) :
    (NaturalLinearMap.ofMatrix M).run x j =
      algebraMap ℤ T (M 0 0) * x 0 := by
  change (M.map (algebraMap ℤ T)).mulVec x j = _
  rw [show j = 0 from Subsingleton.elim _ _]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply]

private theorem component_run (a b : ℤ) (g : Fin V.generatorCount) (s : V.SortAt (V.source g))
    {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) (j : Fin 1) :
    ((V.component g s).natural (datum a b).evaluate).run x j =
      algebraMap ℤ T (if g = 0 then a else b) * x 0 := by
  let e : V.StateIndex := ⟨g, s⟩
  let M : Matrix (Fin 1) (Fin 1) ℤ := (datum a b).edge (V.state e)
  change (NaturalLinearMap.ofMatrix M).run x j = _
  refine (rankOne M x j).trans ?_
  change algebraMap ℤ T (if ((Finite.equivFin V.StateIndex).symm
    (Finite.equivFin V.StateIndex e)).1 = 0 then a else b) * x 0 = _
  rw [Equiv.symm_apply_apply]

private theorem identity_run {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) :
    (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x = x := by
  funext j
  rw [rankOne, show j = 0 from Subsingleton.elim _ _]
  simp

private theorem fixedSquare_iff (a b : ℤ) (i : Fin fixed.count)
    (s : V.SortAt (fixed.path i).source.val) :
    fixed.NaturalSquare c (datum a b).evaluate i s ↔ b * a = 1 := by
  have values (T : Type) [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) :
      ((V.frame (fixed.path i).target (composite.onSort s)).natural (datum a b).evaluate).run
        (composite.run (datum a b).evaluate s x) =
      fun _ => algebraMap ℤ T (b * a) * x 0 := by
    let intermediate : V.SortAt (V.source (1 : Fin 2)) := firstStep.onSort s
    let y : Fin 1 → T := ((V.component (0 : Fin 2) s).natural (datum a b).evaluate).run x
    change (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run
      (((V.component (1 : Fin 2) intermediate).natural (datum a b).evaluate).run y) = _
    rw [identity_run]
    funext j
    refine (component_run a b (1 : Fin 2) intermediate y j).trans ?_
    have firstValue : y 0 = algebraMap ℤ T a * x 0 :=
      (component_run a b (0 : Fin 2) s x (0 : Fin 1)).trans (by rw [if_pos (rfl : (0 : Fin 2) = 0)])
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0), firstValue, map_mul, mul_assoc]
  have reference (T : Type) [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) :
      (NaturalLinearMap.ofMatrix ((fixed.reference i s).map c)).run
        (((V.frame (fixed.path i).source s).natural (datum a b).evaluate).run x) = x := by
    change (NaturalLinearMap.ofMatrix ((1 : Matrix (Fin 1) (Fin 1) ℤ).map c)).run
      ((NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x) = x
    have mappedOne : (1 : Matrix (Fin 1) (Fin 1) ℤ).map c = 1 :=
      Matrix.map_one c (map_zero _) (map_one _)
    rw [mappedOne, identity_run, identity_run]
  constructor
  · intro h
    let one : Fin 1 → ℤ := fun _ => 1
    have atOne := (values ℤ one).symm.trans ((h ℤ one).trans (reference ℤ one))
    simpa only [one, Algebra.algebraMap_self_apply, mul_one] using congrFun atOne (0 : Fin 1)
  · intro h T _ _ x
    have onInput : (fun _ : Fin 1 => algebraMap ℤ T (b * a) * x 0) = x := by
      rw [h, map_one, one_mul]
      funext j
      exact congrArg x (Subsingleton.elim (0 : Fin 1) j)
    exact (values T x).trans (onInput.trans (reference T x).symm)

/-- With exactly the original two generators and the two endpoint frames,
the generated presentation enforces the reference product. -/
theorem fixed_composite_iff (a b : ℤ) :
    SemanticAdmissible L.presentation c (datum a b).evaluate ↔ b * a = 1 := by
  rw [L.semantic_iff]
  constructor
  · intro h
    exact (fixedSquare_iff a b 0 ⟨0, rfl⟩).mp (h.1.fixedPathSquares 0 ⟨0, rfl⟩)
  · intro h
    refine ⟨?_, fun i => i.elim0, fun i => i.elim0⟩
    exact {
      degree := fun p => p.elim0
      equations := ⟨fun i => i.elim0, fun i => i.1.elim0⟩
      preservation := fun i => i.2.val.elim0
      strict := fun i => i.val.elim0
      frames := fun T _ _ _ x => by
        change (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run
            ((NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x) = x ∧
          (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run
            ((NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x) = x
        rw [identity_run, identity_run]
        exact ⟨rfl, rfl⟩
      fixedArrows := fun i => i.1.property.elim
      referenceAndShared := ⟨fun i => i.2.val.elim0, fun i => i.property.elim,
        fun i => i.property.elim⟩
      scalar := fun i => i.elim0
      native := NativeTyping.Source.empty_holds c _
      fixedPathSquares := fun i s => (fixedSquare_iff a b i s).mpr h
      localLaws := ⟨fun i => i.elim0, fun i => i.elim0⟩ }

/-- The chain has no one-letter fixed generators. The composite still rejects doubling. -/
theorem doubled_composite_rejected :
    ¬ SemanticAdmissible L.presentation c (datum 1 2).evaluate :=
  fun h => (by decide : ¬ (2 * 1 = (1 : ℤ))) ((fixed_composite_iff 1 2).mp h)

/-- A product-one assignment is realized by an expression in the actual rules. -/
theorem product_one_actual_rule_evaluates (a b : ℤ) (h : b * a = 1) :
    ∃ x : SyntaxGroupoid (PolynomialRules.presentation L.presentation c),
      ((PolynomialRules.actualEvaluation L.presentation c).obj x).val = (datum a b).evaluate := by
  have hd := (fixed_composite_iff a b).mpr h
  have ha : SyntaxAdmissible L.presentation c (datum a b) Fin.elim0 :=
    (L.syntax_iff c (datum a b) Fin.elim0).mpr
      ⟨(L.semantic_iff c _).mp hd, fun i => i.elim0⟩
  let A : SyntaxObject L.presentation c := ⟨datum a b, Fin.elim0, ha⟩
  let e := PolynomialRules.candidateOfWritten L.presentation c (PolynomialRules.writeRecord L.presentation c A)
  exact ⟨⟨⟨⟨e⟩⟩⟩, congrArg (fun X : SemanticObject L.presentation c => X.val)
    (PolynomialRules.eval_written_normal L.presentation c A)⟩

/-- Every comparison of the admissible diagrams comes from the same matrix-word evaluator. -/
theorem fixed_composite_full_evaluation :
    (PolynomialRules.ruleEvaluation L.presentation c).IsEquivalence := by
  have invariant : L.AdditionalInvariant c := by
    intro A B _ _ _
    exact ⟨fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  exact (L.generated_evaluation c invariant).2.2.2.2

end SHIGURE.ConstrainedChanges.PolynomialCandidates.FixedPathExamples
