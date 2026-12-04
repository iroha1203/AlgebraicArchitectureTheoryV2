import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalWordPreservation

/-! # Polynomial coordinate helpers do not give generator preservation rows -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.CoordinateHelperExamples

open SHIGURE SHIGURE.SemanticChanges WrittenDiagram VertexSignatures MvPolynomial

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
  generatorCount := 2
  source _ := 0
  target _ := 0
  onSort _ := id
  onShared _ _ h := h.elim
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0
  coordinateFixed _ := True

private abbrev g : Fin V.generatorCount := 0
private abbrev s : V.SortAt 0 := ⟨0, rfl⟩
private abbrev hs : V.signature.fixedSort s.val := V.coordinate_is_fixed _ trivial
private abbrev c := RingHom.id ℤ

private abbrev base : Declarations V ℤ where
  translation i :=
    if i.1 = g then .fixedAt s hs (fun j => .coordinateAt s hs (.var (0 : Fin 1)) j)
    else .zero _
  strict i := i.property.elim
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

private def authored : V.AuthoredCharts ℤ where
  declared _ _ := False
  read _ _ _ h := h.1.elim
  assemble _ _ h := h.1.elim
  read_support _ _ _ h := h.1.elim
  assemble_support _ _ h := h.1.elim
  read_parameters _ _ _ h := h.1.elim
  assemble_parameters _ _ h := h.1.elim

private def complete : Declarations.WithAuthoredCharts V ℤ where
  base := base
  charts := authored

private def singleInput (f : Fin V.primitiveCount) : V.signature.InputCoordinate f :=
  ⟨(0 : Fin 1), (0 : Fin 1)⟩

private def datum : SyntaxData V.signature ℤ where
  primitive f _ := X (singleInput f)
  edge i _ _ := if ((Finite.equivFin V.StateIndex).symm i).1 = g then 1 else 0
  frame _ := 1
  frameInverse _ := 1
  parameter := Fin.elim0

private theorem state_value (a : Fin V.generatorCount) (s : V.SortAt (V.source a))
    {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) (j : Fin 1) :
    ((V.component a s).natural datum.evaluate).run x j = if a = g then x j else 0 := by
  rw [ComponentAt.natural, retypeLinear_apply]
  change (∑ l : Fin 1, algebraMap ℤ T (if ((Finite.equivFin V.StateIndex).symm (V.state ⟨a,s⟩)).1 = g then 1 else 0) * x l) = _
  rw [VertexSignatures.state, Equiv.symm_apply_apply, Fin.sum_univ_one]
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  by_cases h : a = g <;> simp [h]

private theorem target_square (i : V.PreservationIndex) : V.TargetSquare i (base.translation i) c datum.evaluate := by
  intro T _ _ x
  funext j
  by_cases h : i.1 = g
  · change ((V.component i.1 (V.sourceOutput i)).natural datum.evaluate).run
        (fun _ => aeval x (X (singleInput i.2.val))) j =
      (base.translation i).value c datum.evaluate _ j
    have translation : base.translation i =
        .fixedAt s hs (fun j => .coordinateAt s hs (.var (0 : Fin 1)) j) := if_pos h
    rw [translation]
    let input : Fin 1 → T := fun l => x ⟨(0 : Fin 1), l⟩
    let output : Fin 1 → T := fun _ =>
      aeval x (X (singleInput i.2.val) : MvPolynomial (V.signature.InputCoordinate i.2.val) ℤ)
    change ((V.component i.1 (V.sourceOutput i)).natural datum.evaluate).run output j =
      ((V.component i.1 (V.sourceInput i (0 : Fin 1))).natural datum.evaluate).run input j
    rw [state_value i.1 (V.sourceOutput i) output j,
      state_value i.1 (V.sourceInput i (0 : Fin 1)) input j]
    simp only [if_pos h, output, input, aeval_X]
    exact congrArg (fun l : Fin 1 => x ⟨(0 : Fin 1), l⟩) (Subsingleton.elim _ _)
  · have translation : base.translation i = .zero _ := if_neg h
    rw [translation]
    change ((V.component i.1 (V.sourceOutput i)).natural datum.evaluate).run _ j = 0
    rw [state_value, if_neg h]

private def noFrame (i : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm i).1.property

private theorem base_holds : SemanticAdmissible base.presentation c datum.evaluate := by
  apply (base.semantic_iff c _).mpr
  refine ⟨?_, fun i => i.elim0, fun i => i.elim0⟩
  exact {
    degree := by
      classical
      rw [coefficients_evaluate]
      intro f j ν hν
      change coeff ν (X (singleInput f) : MvPolynomial _ ℤ) = 0
      rw [coeff_X']
      apply if_neg
      intro h
      subst ν
      change 1 < (Finsupp.single (singleInput f) 1).sum (fun _ n => n) at hν
      simp [Finsupp.sum_single_index] at hν
    equations := ⟨fun i => i.elim0, fun i => i.1.elim0⟩
    preservation := target_square
    strict := fun i => i.property.elim
    frames := fun _ _ _ a => (noFrame a).elim
    fixedArrows := fun i => i.1.property.elim
    referenceAndShared :=
      ⟨fun i => i.1.property.elim, fun i => i.property.elim, fun i => (noFrame i.val).elim⟩
    scalar := fun i => i.elim0
    native := NativeTyping.Source.empty_holds c _
    fixedPathSquares := fun i => i.elim0
    localLaws := ⟨fun i => i.elim0, fun i => i.elim0⟩ }


/-- The completed polynomial presentation admits the coordinate-helper
translation on the first generator and the zero state on the second. -/
theorem coordinate_helper_zero_edge_admissible :
    SemanticAdmissible complete.presentation c datum.evaluate :=
  (complete.semantic_iff c _).mpr
    ⟨(base.semantic_iff c _).mp base_holds, fun i => i.2.2.property.1.elim,
      fun i => i.2.property.1.elim⟩

/-- The second generator has the zero state map on every input. -/
theorem coordinate_helper_following_state_zero (x : Fin 1 → ℤ) :
    ((V.component 1 s).natural datum.evaluate).run x = 0 := by
  funext j
  change ((V.component 1 s).natural datum.evaluate).run x j = (0 : ℤ)
  rw [state_value, if_neg (by decide)]

/-- The helper is not an authored operation of this vertex, so this
polynomial replacement does not define an original Part I translation. -/
theorem coordinate_helper_has_no_authored_support (I : complete.Interpreted) : False := by
  let i : V.PreservationIndex := ⟨g, ⟨0, rfl⟩⟩
  have h := I.primitive_support i
  have translation : base.translation i =
      .fixedAt s hs (fun j => .coordinateAt s hs (.var (0 : Fin 1)) j) := by
    change (if i.1 = g then .fixedAt s hs (fun j => .coordinateAt s hs (.var (0 : Fin 1)) j)
      else (.zero _ : V.Target ℤ i)) = _
    exact if_pos (show i.1 = g from rfl)
  change authored.declared.supports (base.translation i).toPartI at h
  rw [translation] at h
  have excluded : False ∨ (False ∧ ¬ False) := h.1
  exact excluded.elim id And.left

end SHIGURE.ConstrainedChanges.PolynomialCandidates.CoordinateHelperExamples
