import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGeneratorSquares

/-! # A moving observation into a shared fixed carrier

The two private state sorts and their private observations have distinct labels.
The unique generator names two state components, one on its private source and
one on the shared observation sort.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.SharedObservationExamples
open MvPolynomial WrittenDiagram
open SHIGURE.SemanticChanges

private def owner (s : Fin 3) : Ownership (Fin 2) :=
  if s = 2 then .shared (fun _ => True) ⟨0, trivial⟩ else .privateAt (if s = 0 then 0 else 1)

private abbrev sparseShared : Ownership (Fin 2) :=
  Ownership.sharedOfOccurrences
    (fun i : Σ _ : Fin 2, Unit => i.1) ⟨0, ()⟩

/-- A common label read from named occurrences can be present at a single
vertex without adding the declaration to the other vertex. -/
theorem shared_support_from_occurrences :
    sparseShared.At 0 ∧ ¬ sparseShared.At 1 := by
  constructor
  · exact ⟨(), rfl⟩
  · rintro ⟨_, h⟩
    exact (by decide : (1 : Fin 2) ≠ 0) h

/-- An everywhere-absent declaration cannot be represented, even as shared. -/
theorem no_unplaced_label (o : Ownership (Fin 1)) : ¬ ∀ v, ¬ o.At v := by
  intro h
  obtain ⟨v, hv⟩ := o.exists_at
  exact h v hv

/-- An empty diagram has no sort or primitive declaration labels. -/
theorem empty_vertices_have_no_labels (D : VertexSignatures) (empty : D.vertexCount = 0) :
    D.carrierCount = 0 ∧ D.primitiveCount = 0 := by
  have noVertex (v : Fin D.vertexCount) : False := (Fin.cast empty v).elim0
  refine ⟨Nat.eq_zero_of_not_pos ?_, Nat.eq_zero_of_not_pos ?_⟩
  · intro h
    obtain ⟨v, _⟩ := (D.sortOwner ⟨0, h⟩).exists_at
    exact noVertex v
  · intro h
    obtain ⟨v, _⟩ := (D.primitiveOwner ⟨0, h⟩).exists_at
    exact noVertex v

private abbrev V : VertexSignatures where
  vertexCount := 2
  carrierCount := 3
  sortOwner := owner
  rank _ := 1
  primitiveCount := 2
  primitiveOwner p := .privateAt p
  arity _ := 1
  input p _ := if p = 0 then 0 else 1
  output _ := 2
  degree _ := 1
  kind _ := false
  inputAt v p h i := by
    change v = p at h
    subst v
    fin_cases p <;> simp [owner, Ownership.At]
  outputAt v p h := by simp [owner,Ownership.At]
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 1
  source _ := 0
  target _ := 1
  onSort _ s := ⟨if s.val = 2 then 2 else 1, by
    by_cases hs : s.val = 2 <;> simp [hs,owner,Ownership.At]⟩
  onShared g s hs := by
    obtain ⟨s,hs'⟩ := s
    fin_cases s <;> simp [owner,Ownership.Shared] at hs ⊢
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0

/-- The source observation is translated to the actual target observation at its input. -/
private def translation : V.PolynomialTranslation ℤ := by
  rintro ⟨g,p,hp⟩
  change (0 : Fin 2) = p at hp
  subst p
  exact .written (.primitive (⟨1,rfl⟩ : V.PrimitiveAt (V.target g)) (fun i => .var i))

private abbrev L : VertexSignatures.Declarations V ℤ where
  translation := translation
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
private abbrev shared : V.SharedStateIndex :=
  ⟨⟨0, ⟨2, by
    change (owner (2 : Fin 3)).At (0 : Fin 2)
    simp [owner, Ownership.At]⟩⟩, by
      change (owner (2 : Fin 3)).Shared
      simp [owner, Ownership.Shared]⟩

private abbrev moving : V.StateIndex :=
  ⟨0, ⟨0, by
    change (owner (0 : Fin 3)).At (0 : Fin 2)
    simp [owner, Ownership.At]⟩⟩

private def record (n b : ℤ) : SyntaxData V.signature ℤ where
  primitive p _ := C (if p = (0 : Fin 2) then 1 else b) * X ⟨(0 : Fin 1), (0 : Fin 1)⟩
  edge e _ _ := if V.signature.source e = (2 : Fin 3) then n else 1
  frame _ := 1
  frameInverse _ := 1
  parameter := Fin.elim0

private theorem edge_run (n b : ℤ) (i : V.StateIndex) (T : Type) [CommRing T] [Algebra ℤ T]
    (x : Fin 1 → T) (j : Fin 1) :
    ((record n b).evaluate.edge (V.state i)).run x j =
      algebraMap ℤ T (if i.2.val = 2 then n else 1) * x j := by
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  change Finset.univ.sum (fun a : Fin 1 =>
    algebraMap ℤ T (if V.signature.source (V.state i) = (2 : Fin 3) then n else 1) * x a) = _
  simp only [V.state_source, Fin.sum_univ_one]

private theorem primitive_run (n b : ℤ) (p : Fin 2) (T : Type) [CommRing T] [Algebra ℤ T]
    (x : Fin 1 → T) (j : Fin 1) :
    ((record n b).evaluate.primitive p j).run (fun i => x i.2) =
      algebraMap ℤ T (if p = 0 then 1 else b) * x 0 := by
  let a : V.signature.InputCoordinate p := ⟨(0 : Fin 1), (0 : Fin 1)⟩
  change aeval (fun i : V.signature.InputCoordinate p => x i.2)
    (C (if p = (0 : Fin 2) then 1 else b) * X a) = _
  rewrite [map_mul, aeval_C, aeval_X]
  rfl

private def observationSquare (n b : ℤ) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra ℤ T] (x : Fin 1 → T),
    ((record n b).evaluate.edge (V.state shared.val)).run
      (fun j => ((record n b).evaluate.primitive (0 : Fin 2) j).run (fun i => x i.2)) =
      fun j => ((record n b).evaluate.primitive (1 : Fin 2) j).run
        (fun i => ((record n b).evaluate.edge (V.state moving)).run x i.2)

private theorem observation_left (n b : ℤ) (T : Type) [CommRing T] [Algebra ℤ T]
    (x : Fin 1 → T) (j : Fin 1) :
    ((record n b).evaluate.edge (V.state shared.val)).run
        (fun l => ((record n b).evaluate.primitive (0 : Fin 2) l).run (fun i => x i.2)) j =
      algebraMap ℤ T n * x 0 := by
  let y : Fin 1 → T := fun l => ((record n b).evaluate.primitive (0 : Fin 2) l).run (fun i => x i.2)
  have state := edge_run n b shared.val T y j
  have coefficient : (if shared.val.2.val = (2 : Fin 3) then n else 1) = n := if_pos rfl
  rw [coefficient] at state
  have value := primitive_run n b (0 : Fin 2) T x j
  rw [if_pos (rfl : (0 : Fin 2) = 0), map_one, one_mul] at value
  have hy : y j = x 0 := value
  exact state.trans (congrArg (algebraMap ℤ T n * ·) hy)

private theorem observation_right (n b : ℤ) (T : Type) [CommRing T] [Algebra ℤ T]
    (x : Fin 1 → T) (j : Fin 1) :
    ((record n b).evaluate.primitive (1 : Fin 2) j).run
        (fun i => ((record n b).evaluate.edge (V.state moving)).run x i.2) =
      algebraMap ℤ T b * x 0 := by
  let y : Fin 1 → T := ((record n b).evaluate.edge (V.state moving)).run x
  have state := edge_run n b moving T x (0 : Fin 1)
  have coefficient : (if moving.2.val = (2 : Fin 3) then n else 1) = 1 :=
    if_neg (by decide : (0 : Fin 3) ≠ 2)
  rw [coefficient, map_one, one_mul] at state
  have value := primitive_run n b (1 : Fin 2) T y j
  rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at value
  have hy : y 0 = x 0 := state
  exact value.trans (congrArg (algebraMap ℤ T b * ·) hy)

private theorem observation_iff (n b : ℤ) : observationSquare n b ↔ n = b := by
  constructor
  · intro h
    let x : Fin 1 → ℤ := fun _ => 1
    have square := congrFun (h ℤ x) (0 : Fin 1)
    have atOne := (observation_left n b ℤ x 0).symm.trans
      (square.trans (observation_right n b ℤ x 0))
    simpa only [x, Algebra.algebraMap_self_apply, mul_one] using atOne
  · intro h T _ _ x
    funext j
    exact (observation_left n b T x j).trans
      ((congrArg (fun a => algebraMap ℤ T a * x 0) h).trans (observation_right n b T x j).symm)

/-- The actual state maps and observations satisfy their square on all algebras,
but the full generated presentation detects the inadmissible shared state component. -/
theorem doubled_shared_rejected : observationSquare 2 2 ∧
    ¬ SemanticAdmissible L.presentation c (record 2 2).evaluate := by
  refine ⟨(observation_iff _ _).mpr rfl, fun h => ?_⟩
  have sharedId := ((L.semantic_iff c _).mp h).1.referenceAndShared.2.1 shared
  have value := sharedId ℤ (fun _ => 1) (0 : Fin 1)
  change ((record 2 2).evaluate.edge (V.state shared.val)).run
    (fun _ => (1 : ℤ)) (0 : Fin 1) = 1 at value
  have doubled := edge_run 2 2 shared.val ℤ (fun _ => 1) (0 : Fin 1)
  have coefficient : (if shared.val.2.val = (2 : Fin 3) then (2 : ℤ) else 1) = 2 := if_pos rfl
  rw [coefficient, Algebra.algebraMap_self_apply] at doubled
  exact (by decide : (2 : ℤ) * 1 ≠ 1) (doubled.symm.trans value)

/-- Restoring the shared identity exposes the doubled target observation.
With equal observations the square and the shared identity both hold. -/
theorem identity_shared_observation :
    ¬ observationSquare 1 2 ∧ observationSquare 1 1 ∧ (V.sharedState shared).Holds (record 1 1).evaluate := by
  refine ⟨fun h => (by decide : (1 : ℤ) ≠ 2) ((observation_iff _ _).mp h),
    (observation_iff _ _).mpr rfl, ?_⟩
  intro T _ _ x j
  change ((record 1 1).evaluate.edge (V.state shared.val)).run x j = x j
  have value := edge_run 1 1 shared.val T x j
  have coefficient : (if shared.val.2.val = (2 : Fin 3) then (1 : ℤ) else 1) = 1 := if_pos rfl
  rw [coefficient, map_one, one_mul] at value
  exact value

end SHIGURE.ConstrainedChanges.PolynomialCandidates.SharedObservationExamples
