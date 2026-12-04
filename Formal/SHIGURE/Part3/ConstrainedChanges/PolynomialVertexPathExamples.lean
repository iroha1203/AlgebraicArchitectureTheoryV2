import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexPresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleNormalization

/-! # A translated primitive and a parallel relation in the canonical presentation

A single private rank-one sort carries the identity primitive. Its self-loop
translates the primitive to itself and must satisfy the written relation
`h ≫ h = h`. Identity and doubling both preserve the primitive, but the
canonical presentation accepts only the former of the two records.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.VertexPathExamples

open CategoryTheory MvPolynomial WrittenDiagram
open SHIGURE.SemanticChanges
open VertexSignatures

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
  generatorCount := 1
  source _ := 0
  target _ := 0
  onSort _ s := s
  onShared _ _ h := h.elim
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0

/-- The loop translates the identity primitive to its application in the target vertex. -/
private def translation (i : V.PreservationIndex) : V.Target ℤ i :=
  .primitive i.2 (fun j => .var j)

private abbrev loop : V.Word (0 : Fin 1) (0 : Fin 1) := .snoc (0 : Fin 1) .nil

/-- Both words use the same original generator and have the same endpoint sort. -/
private def relation : Relation V where
  source := 0
  target := 0
  lhs := .snoc (0 : Fin 1) loop
  rhs := loop
  targetSort _ := rfl

private abbrev declarations : Declarations V ℤ where
  translation i := .written (translation i)
  strict i := i.property.elim
  referenceValue i := i.1.property.elim
  referenceArrow i := i.1.property.elim
  vectorLawCount := 0
  vectorLaw := Fin.elim0
  scalarLawCount := 0
  scalarLaw := Fin.elim0
  native := NativeTyping.Source.empty V.signature ℤ V.kind V.vertexCount
  relationCount := 1
  relation _ := relation
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0

private abbrev c := RingHom.id ℤ

private def matrix (n : ℤ) : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => n

private abbrev inputCoordinate (p : Fin V.signature.primitiveCount) : V.signature.InputCoordinate p :=
  ⟨(0 : Fin 1), (0 : Fin 1)⟩

/-- Keep the identity primitive and vary the value of the single state component. -/
private def record (n : ℤ) : SyntaxData V.signature ℤ where
  primitive p _ := X (inputCoordinate p)
  edge _ := matrix n
  frame _ := matrix n
  frameInverse _ := matrix n
  parameter := Fin.elim0

private theorem noFrame (a : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm a).1.property

private theorem matrix_run (n : ℤ) {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) (j : Fin 1) :
    (NaturalLinearMap.ofMatrix (matrix n)).run x j = algebraMap ℤ T n * x j := by
  change ((matrix n).map (algebraMap ℤ T)).mulVec x j = _
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply, matrix]

private theorem component_run (n : ℤ) (g : Fin V.generatorCount) (s : V.SortAt (V.source g))
    {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) (j : Fin 1) :
    ((V.component g s).natural (record n).evaluate).run x j = algebraMap ℤ T n * x j := by
  exact matrix_run n x j

private theorem primitive_run (n : ℤ) (p : Fin V.signature.primitiveCount) (j : Fin 1)
    {T : Type} [CommRing T] [Algebra ℤ T] (x : V.signature.InputCoordinate p → T) :
    ((record n).evaluate.primitive p j).run x = x (inputCoordinate p) :=
  aeval_X x (inputCoordinate p)

/-- The nonempty original translation commutes with any multiplier on the loop. -/
theorem translated_primitive_preserved (n : ℤ) (i : V.PreservationIndex) :
    V.TargetSquare i (declarations.translation i) c (record n).evaluate := by
  intro T _ _ x
  funext j
  change ((V.component i.1 (V.sourceOutput i)).natural (record n).evaluate).run
      (fun z => ((record n).evaluate.primitive i.2.val z).run x) j =
    ((record n).evaluate.primitive i.2.val j).run (fun z =>
      ((V.component i.1 (V.sourceInput i z.1)).natural (record n).evaluate).run
        (fun l => x ⟨z.1, l⟩) z.2)
  simp only [primitive_run, inputCoordinate]
  let zero : Fin 1 := 0
  calc
    _ = algebraMap ℤ T n * x ⟨zero, zero⟩ :=
      component_run n i.1 (V.sourceOutput i) (fun _ => x ⟨zero, zero⟩) j
    _ = _ :=
      (component_run n i.1 (V.sourceInput i zero) (fun l => x ⟨zero, l⟩) zero).symm

private theorem transported_run (n : ℤ) {m d : ℕ} (hm : m = 1) (hd : d = 1)
    {T : Type} [CommRing T] [Algebra ℤ T] (x : T) :
    (retypeLinear hm hd (NaturalLinearMap.ofMatrix (matrix n))).run (fun _ => x) =
      fun _ => algebraMap ℤ T n * x := by
  subst m d
  funext j
  exact matrix_run n (fun _ => x) j

/-- The typed loop acts on a constant vector by the matrix multiplier. -/
private theorem typed_arrow_run (n : ℤ) (e : V.signature.TypedArrow)
    {T : Type} [CommRing T] [Algebra ℤ T] (x : T) :
    ((record n).evaluate.typedArrow e).run (fun _ => x) = fun _ => algebraMap ℤ T n * x := by
  rcases e with e | a | a
  · exact transported_run n (V.signature.typedRank_original (V.signature.source e))
      (V.signature.typedRank_original (V.signature.target e)) x
  · exact (noFrame a).elim
  · exact (noFrame a).elim

/-- Each actual loop occurrence contributes one factor of the multiplier. -/
private theorem path_run (n : ℤ) {T : Type} [CommRing T] [Algebra ℤ T]
    {a b : Vertex V.signature} (p : Quiver.Path a b) (x : T) :
    (Paths.lift (arrowModel (record n).evaluate T)).map p (fun _ => x) =
      fun _ => algebraMap ℤ T n ^ p.length * x := by
  induction p with
  | nil =>
    simp only [Paths.lift_nil, Quiver.Path.length_nil, pow_zero, one_mul]
    rfl
  | cons p e ih =>
    cases e with
    | named i =>
      rw [Paths.lift_cons, ModuleCat.comp_apply, ih]
      change ((record n).evaluate.typedArrow (V.signature.typedArrowEquiv.symm i)).run
        (fun _ => algebraMap ℤ T n ^ p.length * x) = _
      rw [typed_arrow_run, Quiver.Path.length_cons, pow_succ', mul_assoc]
      rfl

private theorem length_of_heq {a a' b b' : Vertex V.signature} (ha : a = a') (hb : b = b')
    {p : Quiver.Path a b} {q : Quiver.Path a' b'} (h : HEq p q) : p.length = q.length := by
  cases ha
  cases hb
  exact congrArg Quiver.Path.length (eq_of_heq h)

private theorem state_path_length (g : Fin V.generatorCount) (s : V.SortAt (V.source g)) :
    (V.statePath g s).length = 1 := by
  let e := V.state ⟨g, s⟩
  let p := Quiver.Hom.toPath (V := Vertex V.signature)
    (Edge.named (D := V.signature) (V.signature.typedArrowEquiv (.inl e)))
  have h : HEq (V.statePath g s) p := by
    unfold VertexSignatures.statePath
    exact cast_heq _ _
  have ha := congrArg (fun j => (⟨j⟩ : Vertex V.signature)) (show
      V.signature.originalSort s.val = V.signature.typedShape.source (V.signature.typedArrowEquiv (.inl e)) by
    simp only [DiagramSignature.typedSource_numbered, DiagramSignature.typedSource, e, V.state_source])
  have hb := congrArg (fun j => (⟨j⟩ : Vertex V.signature)) (show
      V.signature.originalSort (V.onSort g s).val =
        V.signature.typedShape.target (V.signature.typedArrowEquiv (.inl e)) by
    simp only [DiagramSignature.typedTarget_numbered, DiagramSignature.typedTarget, e, V.state_target])
  exact (length_of_heq ha hb h).trans rfl

private theorem left_length (s : V.SortAt relation.source) : (relation.expand s).lhs.length = 2 := by
  change ((Quiver.Path.nil.comp (V.statePath (0 : Fin 1) s)).comp (V.statePath (0 : Fin 1) s)).length = 2
  rw [Quiver.Path.nil_comp, Quiver.Path.length_comp, state_path_length]

private theorem right_length (s : V.SortAt relation.source) : (relation.expand s).rhs.length = 1 := by
  change (Quiver.Path.nil.comp (V.statePath (0 : Fin 1) s)).length = 1
  rw [Quiver.Path.nil_comp, state_path_length]

/-- Evaluate the two expanded words of the written relation at a constant vector. -/
private theorem path_values (n : ℤ) (s : V.SortAt relation.source)
    {T : Type} [CommRing T] [Algebra ℤ T]
    (x : ∀ i, Fin (V.signature.typedShape.rank (((relation.expand s).equation (k := ℤ)).lawContext i)) → T)
    (a : T) (hx : x (0 : Fin 1) = fun _ => a) :
    (record n).evaluate.evalTyped c x ((relation.expand s).equation (k := ℤ)).left =
      (fun _ => algebraMap ℤ T n ^ 2 * a) ∧
    (record n).evaluate.evalTyped c x ((relation.expand s).equation (k := ℤ)).right =
      (fun _ => algebraMap ℤ T n * a) := by
  constructor
  · change (record n).evaluate.evalTyped c x (pathTerm (.variable (0 : Fin 1)) (relation.expand s).lhs) = _
    rw [eval_pathTerm]
    change (Paths.lift (arrowModel (record n).evaluate T)).map (relation.expand s).lhs (x (0 : Fin 1)) = _
    rw [hx]
    refine (path_run n (T := T) (relation.expand s).lhs a).trans ?_
    rw [left_length s]
    rfl
  · change (record n).evaluate.evalTyped c x (pathTerm (.variable (0 : Fin 1)) (relation.expand s).rhs) = _
    rw [eval_pathTerm]
    change (Paths.lift (arrowModel (record n).evaluate T)).map (relation.expand s).rhs (x (0 : Fin 1)) = _
    rw [hx]
    refine (path_run n (T := T) (relation.expand s).rhs a).trans ?_
    rw [right_length s, pow_one]
    rfl

/-- On the rank-one source every input vector is constant, so the identity satisfies the relation. -/
private theorem identity_relation (s : V.SortAt relation.source) :
    EquationHolds c (record 1).evaluate (relation.expand s).equation := by
  intro T _ _ x
  let e : Fin (V.signature.typedShape.rank (V.signature.originalSort s.val)) ≃ Fin 1 :=
    finCongr (V.signature.typedRank_original s.val)
  let j := e.symm (0 : Fin 1)
  have hx : x (0 : Fin 1) = fun _ => x (0 : Fin 1) j := by
    funext i
    exact congrArg (x (0 : Fin 1)) (e.injective (Subsingleton.elim (e i) (e j)))
  obtain ⟨hl, hr⟩ := path_values 1 s x (x (0 : Fin 1) j) hx
  simp only [hl, hr, map_one, one_pow]

/-- Doubling violates the expanded relation at the vector with coordinate one. -/
private theorem doubled_relation_fails : ¬ declarations.Equations c (record 2).evaluate := by
  intro h
  let s : V.SortAt relation.source := ⟨0, rfl⟩
  have hpath := h.paths ⟨(0 : Fin 1), s⟩ ℤ (fun _ _ => 1)
  change (record 2).evaluate.evalTyped c (fun _ _ => (1 : ℤ)) ((relation.expand s).equation (k := ℤ)).left =
    (record 2).evaluate.evalTyped c (fun _ _ => (1 : ℤ)) ((relation.expand s).equation (k := ℤ)).right at hpath
  obtain ⟨hl, hr⟩ := path_values 2 s (fun _ _ => (1 : ℤ)) 1 rfl
  rw [hl, hr] at hpath
  have hvalue := congrFun hpath (Fin.cast (V.signature.typedRank_original s.val).symm (0 : Fin 1))
  apply (by decide : ¬ ((2 : ℤ) ^ 2 * 1 = 2 * 1))
  simpa only [Algebra.algebraMap_self_apply] using hvalue

/-- The canonical presentation accepts the identity loop and its translated identity primitive. -/
theorem identity_loop_admissible : SemanticAdmissible declarations.presentation c (record 1).evaluate := by
  apply (declarations.semantic_iff c _).mpr
  refine ⟨⟨?_, ⟨fun i => i.elim0, fun i => identity_relation i.2⟩, translated_primitive_preserved 1,
    fun i => i.property.elim, fun _ _ _ a => (noFrame a).elim, fun i => i.1.property.elim,
    ⟨fun i => i.1.property.elim, fun i => i.property.elim, fun i => (noFrame i.val).elim⟩,
    fun i => i.elim0, NativeTyping.Source.empty_holds c _, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.2.val.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  rw [coefficients_evaluate]
  intro f j ν h
  apply coeff_eq_zero_of_totalDegree_lt
  change (X (inputCoordinate f) : MvPolynomial (V.signature.InputCoordinate f) ℤ).totalDegree < _
  rw [totalDegree_X]
  exact h

/-- Doubling still preserves the primitive and fails the written parallel paths on input one. -/
theorem doubled_loop_rejected :
    (∀ i, V.TargetSquare i (declarations.translation i) c (record 2).evaluate) ∧
    ¬ declarations.Equations c (record 2).evaluate ∧
    ¬ SemanticAdmissible declarations.presentation c (record 2).evaluate :=
  ⟨translated_primitive_preserved 2, doubled_relation_fails,
    fun h => doubled_relation_fails ((declarations.semantic_iff c _).mp h).1.equations⟩

/-- The identity loop passes the canonical assembly guard. -/
theorem identity_loop_syntax_admissible :
    SyntaxAdmissible declarations.presentation c (record 1) Fin.elim0 := by
  apply (declarations.syntax_iff c (record 1) Fin.elim0).mpr
  exact ⟨(declarations.semantic_iff c _).mp identity_loop_admissible, fun i => i.elim0⟩

/-- A closed expression in the original rule system evaluates to the accepted canonical record. -/
theorem identity_loop_actual_rule_evaluates :
    ∃ x : SyntaxGroupoid (PolynomialRules.presentation declarations.presentation c),
      ((PolynomialRules.actualEvaluation declarations.presentation c).obj x).val = (record 1).evaluate := by
  let a : SyntaxObject declarations.presentation c :=
    ⟨record 1, Fin.elim0, identity_loop_syntax_admissible⟩
  let e := PolynomialRules.candidateOfWritten declarations.presentation c
    (PolynomialRules.writeRecord declarations.presentation c a)
  exact ⟨⟨⟨⟨e⟩⟩⟩, congrArg Subtype.val (PolynomialRules.eval_written_normal declarations.presentation c a)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.VertexPathExamples
