import Formal.SHIGURE.Part7.LocalReconstruction.CopyingPreservationExamples

/-! # Translated predicates and graphs on an actual product spectrum (Theorem 22.2a)

## Implementation notes

The model has two distinct constant sections on the whole test. A single
equality atom compares those sections before and after retyping. The
functional graph of an interpreted total symbol accepts one output and
excludes a different one. The same primitive entries are checked against
two choices of the Law.
-/

namespace SHIGURE.Reconstruction.SheafExamples

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying SheafTables CopyingTables SemanticChanges

universe u

noncomputable section

variable (k : Type u) [CommRing k]

/-- A formula with a fixed two-coordinate input, using just equality at the carrier. -/
def sameLabel : Atomic twoValueSignature.{u} [PUnit.unit, PUnit.unit] :=
  .eq .here (.there .here)

/-- The first coordinate is fixed. The second can be either constant section. -/
def pairInput (b : Bool) :
    (entries k).Sections [PUnit.unit, PUnit.unit] (whole k) :=
  Assignment.cons (X := fun _ : PUnit.{u + 1} =>
    LocallyConstant (productSpectrum k) (ULift.{u} Bool)) (s := PUnit.unit)
    (label k true)
    (Assignment.cons (s := PUnit.unit) (label k b) Assignment.empty)

/-- One point of the actual spectrum already separates the two constants. -/
theorem labels_distinct [Nontrivial k] : label k true ≠ label k false := by
  intro h
  let p : productSpectrum k := Classical.choice (inferInstance : Nonempty (PrimeSpectrum (k × k)))
  exact Bool.false_ne_true (congrArg
    (fun a : LocallyConstant (productSpectrum k) (ULift.{u} Bool) => (a p).down) h.symm)

/-- Equality is tested on the original section values. -/
theorem atom_pair [Nontrivial k] :
    (entries k).atom (whole k) (pairInput k true) sameLabel ∧
      ¬ (entries k).atom (whole k) (pairInput k false) sameLabel :=
  ⟨rfl, labels_distinct k⟩

/-- The recursive local formula evaluator gives the same two distinct answers. -/
theorem formula_pair [Nontrivial k] :
    (entries k).formula (.atom sameLabel) (whole k) (pairInput k true) ∧
      ¬ (entries k).formula (.atom sameLabel) (whole k) (pairInput k false) :=
  atom_pair k

/-- Retyping both coordinates along the identity still tests their actual equality. -/
theorem predicate_pair [Nontrivial k] :
    let i := Interpretation.identity eitherValue.{u}
    let A := admitted k
    translatedPredicate i A (Γ := [PUnit.unit, PUnit.unit])
      (.atom sameLabel) (whole k) (pairInput k true) ∧
      ¬ translatedPredicate i A (Γ := [PUnit.unit, PUnit.unit])
        (.atom sameLabel) (whole k) (pairInput k false) := by
  intro i A
  exact ⟨rfl, labels_distinct k⟩

/-- At one fixed input the translated constant graph has a global output and rejects
at least one of the two different constant sections. -/
theorem graph_pair [Nontrivial k] :
    let i := Interpretation.identity eitherValue.{u}
    let A := admitted k
    let x : (sheafTuple (A.obj.carrier ∘ i.onSort) []).val.obj (whole k) :=
      ⟨fun j => nomatch j⟩
    (∃ y, translatedGraph i A (.total (ULift.up true)) (whole k) x y) ∧
      ∃ b, ¬ translatedGraph i A (.total (ULift.up true)) (whole k) x (label k b) := by
  intro i A x
  let M := (assembly eitherValue (productSpectrum k)).obj A
  obtain ⟨y, hy, hu⟩ := CopyingTheory.total_graph i M (ULift.up true) (whole k) x
  refine ⟨⟨y, (translatedGraph_iff i A _ _ _ _).mpr hy⟩, ?_⟩
  by_cases h : translatedGraph i A (.total (ULift.up true)) (whole k) x (label k true)
  · refine ⟨false, fun e => labels_distinct k ?_⟩
    exact (hu _ ((translatedGraph_iff i A _ _ _ _).mp h)).trans
      (hu _ ((translatedGraph_iff i A _ _ _ _).mp e)).symm
  · exact ⟨true, h⟩

/-- Every named Law is checked at the reconstructed tables. -/
theorem all_laws_pair [Nontrivial k] :
    Diagram.laws eitherValue _ (entries k) ∧
      ¬ Diagram.laws (designated onlyZero) _ (entries k) :=
  ⟨fun _ => (law_pair k).1, fun h => (law_pair k).2 (h PUnit.unit)⟩

/-- The same test on the assembled sheaf semantics. -/
theorem semantic_pair [Nontrivial k] :
    Diagram.semanticLaws eitherValue _ (entries k).assemble ∧
      ¬ Diagram.semanticLaws (designated onlyZero) _ (entries k).assemble :=
  ⟨(Diagram.laws_iff _ _).mp (all_laws_pair k).1,
    fun h => (all_laws_pair k).2 ((Diagram.laws_iff _ _).mpr h)⟩

/-- The identical primitive answers separate the two full copying properties. -/
theorem property_pair [Nontrivial k] :
    CopyingTables.property eitherValue _ (entries k) ∧
      ¬ CopyingTables.property (designated onlyZero) _ (entries k) :=
  ⟨⟨(simultaneous_pair k).1, (all_laws_pair k).1⟩,
    fun h => (all_laws_pair k).2 h.2⟩

end

end SHIGURE.Reconstruction.SheafExamples
