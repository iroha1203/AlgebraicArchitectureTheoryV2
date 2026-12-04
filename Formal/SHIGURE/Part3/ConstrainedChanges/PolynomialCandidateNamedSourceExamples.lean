import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceModels

/-! # Named Laws and fixed-coordinate conditions retain their separate sources -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.NamedSourceExamples

open SHIGURE MvPolynomial PolynomialDiagramSchema WrittenDiagram VertexSignatures

private abbrev V (rank : ℕ) : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .privateAt 0
  rank _ := rank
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
  parameterCount := 0
  coordinateFixed _ := True

private abbrev geometry (rank : ℕ) : NamedGeometry (V rank) ℤ where
  strict i := i.property.elim
  referenceValue i := i.1.property.elim
  referenceArrow i := i.1.val.elim0
  referenceParameters i := i.1.property.elim
  native := NativeTyping.Source.empty _ _ _ _
  nativeLawSupported i := i.elim0
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0
  fixedPaths := FixedPaths.empty _ _

private abbrev charts (rank : ℕ) (authored : Bool) : LiteralAuthoredCharts (geometry rank).native where
  declared _ _ := authored = true
  read g := g.elim0
  assemble g := g.elim0

private abbrev vector (rank : ℕ) : (V rank).SortAt 0 := ⟨0, rfl⟩

private abbrev resultSort (rank : ℕ) := (V rank).vectorSort 0 (vector rank)

private abbrev sig (rank : ℕ) (authored : Bool) :=
  namedSignature (charts rank authored).declared (geometry rank).native 0

private abbrev primitive (rank : ℕ) : (V rank).PrimitiveAt 0 := ⟨0, rfl⟩

private abbrev pTerm (rank : ℕ) (authored : Bool) :
    SHIGURE.Term (sig rank authored) [] (resultSort rank) :=
  SHIGURE.Term.app (sig := sig rank authored) (Γ := [])
    (Operation.total ⟨Sum.inr ⟨primitive rank, rfl⟩, trivial⟩)
    (fun i => nomatch i)

private abbrev zeroTerm (rank : ℕ) (authored : Bool) :
    SHIGURE.Term (sig rank authored) [] (resultSort rank) :=
  SHIGURE.Term.app (sig := sig rank authored) (Γ := [])
    (Operation.total ⟨Sum.inl (.vectorZero (vector rank)), trivial⟩) (fun i => nomatch i)

private abbrev rankZero (forceZero : Bool) : NamedSource (V 0) ℤ where
  geometry := geometry 0
  charts := charts 0 false
  replacements := ⟨fun i => i.1.elim0, fun i => i.1.elim0⟩
  coordinates := CoordinateConditions.empty _ _
  namedLawCount := 1
  namedLawVertex _ := 0
  namedLaw _ :=
    ⟨0, Fin.elim0, resultSort 0, pTerm 0 false, if forceZero then zeroTerm 0 false else pTerm 0 false⟩

/-- Both written rank-zero equations generate exactly the same (empty)
family of coefficient Law rows. -/
theorem rank_zero_rows_do_not_choose_a_law :
    (rankZero false).presentation = (rankZero true).presentation := by
  have rows : (rankZero false).namedRow = (rankZero true).namedRow := by
    funext i
    exact i.2.elim0
  unfold NamedSource.presentation
  rw [rows]
  rfl

private def abstractStructure :
    SHIGURE.Structure ((rankZero false).namedTheory 0).signature where
  carrier _ := ℤ
  total
    | ⟨.inr _, _⟩, _ => 1
    | ⟨.inl _, _⟩, _ => 0
  quantity
    | .inl p, _ => Bool.noConfusion p.down.property
    | .inr p, _ => Bool.noConfusion p.marked
  relation r := r.elim
  partialDomain p := p.elim
  partialValue p := p.elim

private abbrev rankZeroName (forceZero : Bool) :=
  (rankZero forceZero).originalLawName 0 ⟨0,rfl⟩

/-- Despite equal coefficient rows, the original Law remains p=p and is
distinct from p=zero in the genuine Part I language. -/
theorem rank_zero_original_laws_distinguished :
    (((rankZero false).namedTheory 0).law (rankZeroName false)).Holds abstractStructure ∧
      ¬ (((rankZero true).namedTheory 0).law (rankZeroName true)).Holds abstractStructure := by
  constructor
  · change (SHIGURE.Law.equality (pTerm 0 false) (pTerm 0 false)).Holds abstractStructure
    rw [SHIGURE.Law.holds_equality_totalValue_iff]
    intro _
    rfl
  · change ¬ (SHIGURE.Law.equality (pTerm 0 false) (zeroTerm 0 false)).Holds abstractStructure
    rw [SHIGURE.Law.holds_equality_totalValue_iff]
    intro h
    have h0 := h Assignment.empty
    change (1 : ℤ) = 0 at h0
    exact one_ne_zero h0

private abbrev fixedTwo : (V 2).signature.fixedSort (vector 2).val :=
  (V 2).coordinate_is_fixed _ trivial

private abbrev coordinateClause : LocalScalarLaw (V 2) ℤ where
  vertex := 0
  inputCount := 0
  input := Fin.elim0
  lhs := .coordinateAt (vector 2) fixedTwo (.primitive (primitive 2) (fun i => (show Fin 0 from i).elim0)) (0 : Fin 2)
  rhs := .scalar 0

private abbrev coordinateConditions : CoordinateConditions (V 2) ℤ :=
  { CoordinateConditions.empty _ _ with
    localScalarCount := 1
    localScalar := fun _ => coordinateClause }

private abbrev scalarOne :
    SHIGURE.Term (sig 2 true) [] none :=
  SHIGURE.Term.app (sig := sig 2 true) (Γ := [])
    (Operation.total ⟨Sum.inl (.scalarConstant 1), trivial⟩) (fun i => nomatch i)

private abbrev readSecond :
    SHIGURE.Term (sig 2 true) [] none :=
  let keep : (charts 2 true).declared.includes (.inl ⟨⟨vector 2,fixedTwo⟩, (1 : Fin 2)⟩) :=
    Or.inr ⟨rfl, fun h => h.elim⟩
  SHIGURE.Term.app (sig := sig 2 true) (Γ := [])
    (Operation.total ⟨Sum.inl (.coordinate (vector 2) fixedTwo (1 : Fin 2)), keep⟩)
    (fun i => Assignment.cons (pTerm 2 true) Assignment.empty i)

private def rankTwoBare : NamedSource (V 2) ℤ where
  geometry := geometry 2
  charts := charts 2 false
  replacements := ⟨fun i => i.1.elim0, fun i => i.1.elim0⟩
  coordinates := coordinateConditions
  namedLawCount := 0
  namedLawVertex := Fin.elim0
  namedLaw i := i.elim0

private def rankTwoAuthored : NamedSource (V 2) ℤ where
  geometry := geometry 2
  charts := charts 2 true
  replacements := ⟨fun i => i.1.elim0, fun i => i.1.elim0⟩
  coordinates := coordinateConditions
  namedLawCount := 1
  namedLawVertex _ := 0
  namedLaw _ := ⟨0, Fin.elim0, none, readSecond, scalarOne⟩

private abbrev c := RingHom.id ℤ

private def dataTwo (a b : ℤ) : SyntaxData (V 2).signature ℤ where
  primitive _ j := C (if j = (0 : Fin 2) then a else b)
  edge i := ((Finite.equivFin (V 2).StateIndex).symm i).1.elim0
  frame i := ((Finite.equivFin (V 2).FrameIndex).symm i).1.property.elim
  frameInverse i := ((Finite.equivFin (V 2).FrameIndex).symm i).1.property.elim
  parameter := Fin.elim0

/-- The same rank-two coordinate condition tests the first coefficient on
every algebra even though the private chart has no original readout name. -/
theorem rank_two_bare_coordinate_condition (a b : ℤ) :
    (rankTwoBare.coordinates.localScalar (0 : Fin 1)).Holds c (dataTwo a b).evaluate ↔ a = 0 := by
  constructor
  · intro h
    change coordinateClause.Holds c (dataTwo a b).evaluate at h
    have value := h ℤ (fun i => (show Fin 0 from i).elim0)
    change aeval (_ : (V 2).signature.InputCoordinate (0 : Fin 1) → _)
      (C (if (0 : Fin 2) = 0 then a else b)) = algebraMap ℤ ℤ (c 0) at value
    simpa only [if_pos rfl, aeval_C, Algebra.algebraMap_self_apply, RingHom.id_apply] using value
  · rintro rfl T _ _ x
    change aeval (_ : (V 2).signature.InputCoordinate (0 : Fin 1) → _)
      (C (if (0 : Fin 2) = 0 then 0 else b)) = algebraMap ℤ T (c 0)
    rw [if_pos rfl, aeval_C]
    rfl

/-- The authored readout is retained in the literal required Law of the
same rank-two input that independently checks its first coordinate. -/
theorem rank_two_authored_law_exact :
    ((rankTwoAuthored.namedTheory 0).law (rankTwoAuthored.originalLawName 0 ⟨(0 : Fin 1),rfl⟩)) =
      SHIGURE.Law.equality readSecond scalarOne :=
  rfl

private def noFrameTwo (i : Fin (V 2).signature.fixedCount) : False :=
  ((Finite.equivFin (V 2).FrameIndex).symm i).1.property

private theorem rankTwoCoordinateDisplay (a b : ℤ) (ha : a = 0) :
    SemanticAdmissible rankTwoAuthored.coordinateDisplay.presentation c (dataTwo a b).evaluate := by
  apply (rankTwoAuthored.coordinateDisplay.semantic_iff c _).mpr
  refine ⟨⟨?_, fun i => i.elim0, fun i => i.elim0⟩,
    ⟨fun i => i.1.elim0, fun i => i.1.elim0⟩⟩
  exact {
    degree := by
      rw [coefficients_evaluate]
      intro f j ν h
      have hν : ν = 0 := by
        ext i
        exact i.1.elim0
      subst ν
      simp at h
    equations := ⟨fun i => i.elim0, fun i => i.1.elim0⟩
    preservation := fun i => i.1.elim0
    strict := fun i => i.property.elim
    frames := fun _ _ _ i => (noFrameTwo i).elim
    fixedArrows := fun i => i.1.val.elim0
    referenceAndShared :=
      ⟨fun i => i.1.property.elim, fun i => i.property.elim, fun i => (noFrameTwo i.val).elim⟩
    scalar := fun i => i.elim0
    native := NativeTyping.Source.empty_holds c _
    fixedPathSquares := fun i => i.elim0
    localLaws := ⟨fun i => i.elim0, fun i => by
      change coordinateClause.Holds c (dataTwo a b).evaluate
      exact (rank_two_bare_coordinate_condition a b).mpr ha⟩
    parameters := fun i => i.1.elim0 }

private theorem rankTwoNamedCondition (a b : ℤ)
    (T : Type) [CommRing T] [Algebra ℤ T]
    (h : algebraMap ℤ T b = algebraMap ℤ T 1) :
    (rankTwoAuthored.namedLaw (0 : Fin 1)).law.Holds
      (namedStructure (T := T) (charts 2 true).declared (geometry 2).native c (dataTwo a b).evaluate) := by
  change (SHIGURE.Law.equality readSecond scalarOne).Holds
    (namedStructure (T := T) (charts 2 true).declared (geometry 2).native c (dataTwo a b).evaluate)
  rw [SHIGURE.Law.holds_equality_totalValue_iff]
  intro _
  change aeval (_ : (V 2).signature.InputCoordinate (0 : Fin 1) → _)
    (C (if (1 : Fin 2) = 0 then a else b)) = algebraMap ℤ T (c 1)
  rw [if_neg (by decide), aeval_C]
  exact h

/-- One evaluated candidate satisfies both the independent fixed-coordinate
clause and the literal required Law of the original named theory. -/
theorem rank_two_full_candidate :
    SemanticAdmissible rankTwoAuthored.presentation c (dataTwo 0 1).evaluate := by
  apply (rankTwoAuthored.semantic_iff c _).mpr
  constructor
  · apply (rankTwoAuthored.realization_semantic_iff c _).mpr
    exact ⟨rankTwoCoordinateDisplay 0 1 rfl,
      ⟨fun i => i.1.property.elim, fun i => i.1.property.elim,
        ⟨fun i => i.1.property.elim, fun i => i.1.property.elim⟩,
        fun i => i.1.property.elim⟩,
      fun i => i.1.elim0⟩
  · intro i T _ _
    exact rankTwoNamedCondition 0 1 T rfl

/-- Changing only the tested coordinate excludes the datum even when the
literal named Law holds. -/
theorem rank_two_coordinate_condition_excludes :
    ¬ SemanticAdmissible rankTwoAuthored.presentation c (dataTwo 1 1).evaluate := by
  intro h
  have realization := ((rankTwoAuthored.semantic_iff c _).mp h).1
  have coord := ((rankTwoAuthored.realization_semantic_iff c _).mp realization).1
  have first := ((rankTwoAuthored.coordinateDisplay.semantic_iff c _).mp coord).1.1.localLaws.2
    (0 : Fin 1)
  exact one_ne_zero ((rank_two_bare_coordinate_condition 1 1).mp first)

/-- Changing only the authored readout excludes the datum even when its
independent fixed-coordinate condition holds. -/
theorem rank_two_named_law_excludes :
    ¬ SemanticAdmissible rankTwoAuthored.presentation c (dataTwo 0 0).evaluate := by
  intro h
  have declared := ((rankTwoAuthored.semantic_iff c _).mp h).2 (0 : Fin 1) ℤ
  change (SHIGURE.Law.equality readSecond scalarOne).Holds
    (namedStructure (T := ℤ) (charts 2 true).declared (geometry 2).native c (dataTwo 0 0).evaluate)
    at declared
  rw [SHIGURE.Law.holds_equality_totalValue_iff] at declared
  have hvalue := declared Assignment.empty
  change aeval (_ : (V 2).signature.InputCoordinate (0 : Fin 1) → _)
    (C (if (1 : Fin 2) = 0 then (0 : ℤ) else 0)) = algebraMap ℤ ℤ (c 1) at hvalue
  exact zero_ne_one (by simpa only [ite_self, aeval_C, Algebra.algebraMap_self_apply, RingHom.id_apply] using hvalue)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.NamedSourceExamples
