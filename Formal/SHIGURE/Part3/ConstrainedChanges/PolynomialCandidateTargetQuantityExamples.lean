import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGeneratorSquares

/-! # A fixed scalar-valued translation with no multiplication or unit primitive

Two vertices have their own nullary quantity and share one rank-one scalar
sort. For the single generator, the two translations send the source quantity
to the square of the target quantity and to the coefficient one, respectively.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.TargetQuantityExamples

open MvPolynomial WrittenDiagram
open SHIGURE.SemanticChanges
open VertexSignatures

private abbrev V : VertexSignatures where
  vertexCount := 2
  carrierCount := 1
  sortOwner _ := .shared (fun _ => True) ⟨0, trivial⟩
  rank _ := 1
  primitiveCount := 2
  primitiveOwner p := .privateAt p
  arity _ := 0
  input _ := Fin.elim0
  output _ := 0
  degree _ := 0
  kind _ := true
  inputAt _ _ _ i := i.elim0
  outputAt _ _ _ := trivial
  sharedInput _ h := h.elim
  sharedOutput _ _ := trivial
  generatorCount := 1
  source _ := 0
  target _ := 1
  onSort _ s := ⟨s.val,trivial⟩
  onShared _ _ _ := rfl
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0

private def readTarget (i : V.PreservationIndex) :
    V.TargetScalar (V.target i.1) ℤ (fun z => V.onSort i.1 (V.sourceInput i z)) :=
  .coordinate ⟨0,trivial⟩ trivial (.primitive (⟨1,rfl⟩ : V.PrimitiveAt (V.target i.1)) (fun j => j.elim0)) 0

private def translation (square : Bool) : V.PolynomialTranslation ℤ :=
  fun i => .written (.fixed (V.onSort i.1 (V.sourceOutput i)) trivial
    (fun _ => if square then .mul (readTarget i) (readTarget i) else .scalar 1))

private abbrev L (square : Bool) : V.Declarations ℤ where
  translation := translation square
  strict p := p.property.elim
  referenceValue i := i.1.property.elim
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

private abbrev c := RingHom.id ℤ
private def datum (a b : ℤ) : SyntaxData V.signature ℤ where
  primitive (p : Fin 2) _ := C (if p = (0 : Fin 2) then a else b)
  edge _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  frame _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  frameInverse _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  parameter := Fin.elim0

private theorem id_run {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) :
    (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x = x := by
  change ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (algebraMap ℤ T)).mulVec x = x
  rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec]

private theorem component_run (a b : ℤ) (g : Fin V.generatorCount) (s : V.SortAt (V.source g))
    {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) :
    ((V.component g s).natural (datum a b).evaluate).run x = x := by
  funext j
  rw [ComponentAt.natural, retypeLinear_apply]
  change (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x j = x j
  exact congrFun (id_run x) j

private theorem target_iff (square : Bool) (a b : ℤ) (i : V.PreservationIndex) :
    V.TargetSquare i ((L square).translation i) c (datum a b).evaluate ↔ a = if square then b*b else 1 := by
  have sourceName : i.2.val = 0 := i.2.property.symm
  have one (T : Type) [CommRing T] [Algebra ℤ T] (x : V.signature.InputCoordinate i.2.val → T) :
      (((V.component i.1 (V.sourceOutput i)).natural (datum a b).evaluate).run
        (fun j => ((datum a b).evaluate.primitive i.2.val j).run x) =
       ((L square).translation i).value c (datum a b).evaluate
         (fun z => ((V.component i.1 (V.sourceInput i z)).natural (datum a b).evaluate).run (fun j => x ⟨z,j⟩))) ↔
       algebraMap ℤ T a = algebraMap ℤ T (if square then b*b else 1) := by
    let y z := ((V.component i.1 (V.sourceInput i z)).natural (datum a b).evaluate).run (fun j => x ⟨z, j⟩)
    change (_ = ((L square).translation i).value c (datum a b).evaluate y) ↔ _
    rw [component_run]
    have sourceValue : (fun j => ((datum a b).evaluate.primitive i.2.val j).run x) =
        fun _ : Fin 1 => algebraMap ℤ T a := by
      funext j
      change aeval x (C (if i.2.val = (0 : Fin 2) then a else b)) = algebraMap ℤ T a
      rw [if_pos sourceName, MvPolynomial.aeval_C]
    have targetRead : (readTarget i).value c (datum a b).evaluate y = algebraMap ℤ T b := by
      change aeval (_ : V.signature.InputCoordinate (1 : Fin 2) → T)
        (C (if (1 : Fin 2) = 0 then a else b)) = algebraMap ℤ T b
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0), MvPolynomial.aeval_C]
    have targetValue : ((L square).translation i).value c (datum a b).evaluate y =
        fun _ : Fin 1 => algebraMap ℤ T (if square then b * b else 1) := by
      funext j
      cases square with
      | false => rfl
      | true =>
        change (readTarget i).value c (datum a b).evaluate y *
          (readTarget i).value c (datum a b).evaluate y = algebraMap ℤ T (b * b)
        rw [targetRead, map_mul]
    constructor
    · intro h
      exact congrFun (sourceValue.symm.trans (h.trans targetValue)) (0 : Fin 1)
    · intro h
      exact sourceValue.trans ((funext fun _ : Fin 1 => h).trans targetValue.symm)
  constructor
  · intro h
    simpa only [Algebra.algebraMap_self_apply] using (one ℤ (fun z => z.1.elim0)).mp (h ℤ _)
  · intro h T _ _ x
    exact (one T x).mpr (congrArg (algebraMap ℤ T) h)

/-- Exact acceptance by the full generated presentation for either choice of target expression. -/
theorem accepted_iff (square : Bool) (a b : ℤ) :
    SemanticAdmissible (L square).presentation c (datum a b).evaluate ↔ a = if square then b*b else 1 := by
  constructor
  · intro h
    let i : V.PreservationIndex := ⟨0,⟨0,rfl⟩⟩
    exact (target_iff square a b i).mp ((((L square).semantic_iff c _).mp h).1.preservation i)
  · intro h
    apply ((L square).semantic_iff c _).mpr
    refine ⟨⟨?_,⟨fun z => z.elim0,fun z => z.1.elim0⟩,fun i => (target_iff square a b i).mpr h,
      fun z => z.property.elim,?_,fun z => z.1.property.elim,?_,fun z => z.elim0, NativeTyping.Source.empty_holds c _, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.2.val.elim0⟩,
      fun z => z.elim0,fun z => z.elim0⟩
    · rw [coefficients_evaluate]
      intro p j ν hν
      letI : IsEmpty (V.signature.InputCoordinate p) := ⟨fun z => z.1.elim0⟩
      have same : ν = 0 := Subsingleton.elim _ _
      simp [same] at hν
    · intro T _ _ f x
      have inv := (id_run ((NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x)).trans (id_run x)
      exact ⟨inv,inv⟩
    · refine ⟨fun z => z.1.property.elim,?_,fun _ T _ _ x => id_run x⟩
      intro z T _ _ x j
      change (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).run x j = x j
      exact congrFun (id_run x) j

/-- At target quantity two, the square translation accepts source four and rejects source two. -/
theorem square_accepts_four :
    SemanticAdmissible (L true).presentation c (datum 4 2).evaluate ∧
    ¬ SemanticAdmissible (L true).presentation c (datum 2 2).evaluate :=
  ⟨(accepted_iff true 4 2).mpr (by decide), fun h => (by decide : (2 : ℤ) ≠ 2*2) ((accepted_iff true 2 2).mp h)⟩

/-- At the same target quantity, the constant translation accepts one and rejects four. -/
theorem constant_accepts_one :
    SemanticAdmissible (L false).presentation c (datum 1 2).evaluate ∧
    ¬ SemanticAdmissible (L false).presentation c (datum 4 2).evaluate :=
  ⟨(accepted_iff false 1 2).mpr rfl, fun h => (by decide : (4 : ℤ) ≠ 1) ((accepted_iff false 4 2).mp h)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.TargetQuantityExamples
