import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialOmittedLawQuotientContext

/-! # The retained quotient detects the two actual cyclic representatives -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.OmittedLawQuotient

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

/-- The actual original selection retypes the same retained raw programs
as interpretations of the actual selected polynomial equation theory. -/
def retainedRepresentative (f : Multiplicative (ZMod 2)) :
    Interpretation (equationTheory (selectedEquation keep)) (equationTheory (selectedEquation keep)) :=
  crossSelectedEquationInterpretation keep keep (representative_kept f).restrictedInterpretation

/-- The retained theory functor uses exactly the restriction of the cyclic
raw representative, including the actual chosen original support. -/
theorem retainedTheoryData_map (f : indexPoint ⟶ indexPoint) :
    (((indexedContextTheoryData family shape (fun _ => rfl) originalIndex selection contextInput).theory
      Vertex.point).map f).hom = Theory.ofInterpretation (retainedRepresentative f) :=
  rfl

/-- The single retained sort is the old sort with its declaration witness. -/
abbrev retainedSort : (Selected.signature keep).SortType := ⟨(), sort_kept ()⟩

/-- Select the actual retained name of each old nullary operation. -/
def retainedName (b : Bool) : Selected.Total keep := ⟨b, total_kept b⟩

/-- Test term for Construction 7.5. Each retained nullary symbol gives a term in any variable
context for distinguishing the two restricted representatives. -/
def retainedConstant (b : Bool) {Γ : List (Selected.signature keep).SortType} :
    Term (Selected.signature keep) Γ retainedSort :=
  .app (Operation.total (sig := Selected.signature keep) (retainedName b)) (fun {_} i => nomatch i)

/-- Taking the actual restriction of a nullary replacement preserves its
chosen original constant name. -/
theorem retainedRepresentative_operation (f : Multiplicative (ZMod 2)) (b : Bool) :
    (retainedRepresentative f).translation.operation (Operation.total (sig := Selected.signature keep) (retainedName b)) =
      retainedConstant (Γ := []) (permuteConstant f b) := by
  change Term.app (Operation.total (sig := Selected.signature keep) (retainedName (permuteConstant f b))) _ = _
  apply congrArg (Term.app (Operation.total (sig := Selected.signature keep) (retainedName (permuteConstant f b))))
  funext s i
  exact nomatch i

/-- Use the two previously defined independent Bool values for the two
retained original names. -/
def retainedStructure : Structure (Selected.signature keep) where
  carrier _ := Bool
  total b _ := NameOnlyBasicExamples.ambientStructure.total b.val Assignment.empty
  relation r := nomatch r.val
  partialDomain p := nomatch p.val
  partialValue p := nomatch p.val
  quantity q := nomatch q.val

/-- The Bool structure models the actual selected theory since the only
required Law was omitted. -/
theorem retainedStructure_holds :
    (equationTheory (selectedEquation keep)).Holds retainedStructure := by
  intro l
  exact (l.val.property l.val.val rfl).elim

/-- The Boolean output assignment belongs to the actual retained sort. -/
def retainedOutput (b : Bool) :
    Assignment retainedStructure.carrier [retainedSort] :=
  Assignment.cons b Assignment.empty

/-- Evaluation of the two actual retained nullary term graphs distinguishes
their existing Bool values. -/
theorem retainedConstant_graph_holds (b value : Bool) :
    (retainedConstant (Γ := []) b).graph.Holds retainedStructure (retainedOutput value) ↔ b = value := by
  change True ∧ (Atomic.graph (Operation.total (sig := Selected.signature keep) (retainedName b)) _ .here).Holds
    retainedStructure (retainedOutput value) ↔ _
  rw [true_and, Atomic.holds_graph, Structure.graph_total_iff]
  rfl

/-- In the retained quotient the original identity arrow and the cyclic
swap have different graph meanings in the actual selected Boolean model. -/
theorem retainedRepresentative_classes_ne :
    Theory.ofInterpretation (retainedRepresentative (𝟙 indexPoint)) ≠
      Theory.ofInterpretation (retainedRepresentative swapArrow) := by
  intro equal
  have comparison := (Theory.ofInterpretation_eq_iff _ _).mp equal
  obtain ⟨sorts, operations, _, _⟩ := comparison
  have sortRefl : sorts = rfl := Subsingleton.elim _ _
  cases sortRefl
  obtain ⟨tree⟩ := (operations (Operation.total (sig := Selected.signature keep) (retainedName false))).1
  rw [retainedRepresentative_operation, retainedRepresentative_operation] at tree
  change Derivation (equationTheory (selectedEquation keep))
    (retainedConstant (Γ := []) false).graph (retainedConstant (Γ := []) true).graph at tree
  have held := (retainedConstant_graph_holds false false).2 rfl
  have bad := tree.sound retainedStructure retainedStructure_holds (retainedOutput false) held
  exact Bool.noConfusion ((retainedConstant_graph_holds true false).1 bad)

/-- The actual derived selected theory functor distinguishes the two
arrows before any change of their common-shaped presentation. -/
theorem rawRetainedTheory_arrows_ne :
    ((indexedContextTheoryData family shape (fun _ => rfl) originalIndex selection contextInput).theory
      Vertex.point).map (𝟙 indexPoint) ≠
    ((indexedContextTheoryData family shape (fun _ => rfl) originalIndex selection contextInput).theory
      Vertex.point).map swapArrow := by
  intro equal
  apply retainedRepresentative_classes_ne
  rw [← retainedTheoryData_map, ← retainedTheoryData_map, equal]

/-- Both cyclic arrows have the same actual original quotient theory
part at the fixed vertex. The original index is built from that quotient. -/
theorem originalTheory_arrows_eq :
    (originalIndex.theory.toTheoryIndex.theory Vertex.point).map (𝟙 indexPoint) =
      (originalIndex.theory.toTheoryIndex.theory Vertex.point).map swapArrow :=
  rfl

/-- A supposed supported witness would identify both distinct retained
theory arrows already at the underlying context theory. -/
theorem not_raw_indexedEndpointQuotientSupport :
    ¬ IndexedEndpointQuotientSupport family shape (fun _ => rfl) originalIndex selection
      contextInput indexPoint Vertex.point := by
  intro supported
  obtain ⟨⟨witness, keeps⟩⟩ := supported indexPoint (𝟙 indexPoint) swapArrow originalTheory_arrows_eq
  apply rawRetainedTheory_arrows_ne
  apply ObjectProperty.hom_ext
  have selected := witness.restrict_equivalent
    (contextInput.supported.representative ((indexPathVertex (I := Index) shape Vertex.point).map (𝟙 indexPoint)))
    (contextInput.supported.representative ((indexPathVertex (I := Index) shape Vertex.point).map swapArrow))
    keeps
  exact Quotient.sound (crossSelectedEquation_equivalent keep keep selected)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.OmittedLawQuotient
