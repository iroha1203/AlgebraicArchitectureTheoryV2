import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceInterpretation

/-! # Original native component preservation rows and model readout -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.GeneratorTerms

open SHIGURE PolynomialDiagramSchema

variable {V : VertexSignatures} {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra R T]
variable {S : NamedSource V k} (G : S.GeneratorTerms)

/-- The original named theory retains the total-operation boundary. -/
instance namedTheory_isEmptyPartial (v : Fin V.vertexCount) :
    IsEmpty (S.namedTheory v).signature.Partial :=
  namedSignature_isEmptyPartial S.charts.declared S.geometry.native v

/-- One row for each declared native scalar source component on each
generator, indexed by its original declaration. -/
abbrev NativeIndex :=
  Σ g : Fin V.generatorCount, V.NativeComponentAt S.geometry.native (V.source g)

private abbrev translatedInput (i : NativeIndex (S := S))
    (a : Fin (V.arity i.2.primitive.val)) : V.PartISort (V.target i.1) :=
  partISortMap i.1 (V.partIPrimitiveInput (V.source i.1) i.2.primitive a)

private abbrev inputOccurrence (i : NativeIndex (S := S)) (a : Fin (V.arity i.2.primitive.val)) :
    V.SortAt (V.source i.1) :=
  ⟨V.input i.2.primitive.val a, V.inputAt _ _ i.2.primitive.property a⟩

/-- Apply the original generator states to the tuple of arguments of its
native component, in their original order. -/
def nativeStateInputs (i : NativeIndex (S := S)) (A : SemanticData V.signature R)
    (x : V.signature.InputCoordinate i.2.primitive.val → T) :
    Assignment (V.partICarrier (V.target i.1) T) (finContext (translatedInput i)) :=
  finAssignment (translatedInput i)
    (fun a => ((V.component i.1 (inputOccurrence i a)).natural A).run (fun j => x ⟨a,j⟩))

/-- The display requires preservation of the scalar native component
under its own original named term replacement, on every test algebra. -/
def NativeSquare (i : NativeIndex (S := S)) (c : k →+* R) (A : SemanticData V.signature R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : V.signature.InputCoordinate i.2.primitive.val → T),
    (A.primitive i.2.primitive.val i.2.index).run x =
      (G.native i.1 i.2).totalValue (namedStructure S.charts.declared S.geometry.native c A)
        (nativeStateInputs i A x)

/-- Compile the exact original native scalar replacement at the original
translated state inputs. The left side uses the same coefficient slot as
the independent native model. -/
def nativeRow (i : NativeIndex (S := S)) : ScalarEquation V.signature k :=
  let η := Fintype.equivFin (V.signature.InputCoordinate i.2.primitive.val)
  let input := finAssignment (X := PartICoordinateInput (v := V.target i.1) k _)
    (translatedInput i) (fun a =>
      (V.component i.1 (inputOccurrence i a)).term (fun j => .variable (η ⟨a,j⟩)))
  ⟨_, .primitive i.2.primitive.val (fun j => .variable (η j)) i.2.index, buildNamedTerm (G.native i.1 i.2) input⟩

private theorem nativeRow_iff (i : NativeIndex (S := S)) (c : k →+* R) (A : SemanticData V.signature R) :
    (G.nativeRow i).Holds c A ↔ G.NativeSquare i c A := by
  let η := Fintype.equivFin (V.signature.InputCoordinate i.2.primitive.val)
  have atInput (T : Type u) [CommRing T] [Algebra R T] (y : Fin (G.nativeRow i).arity → T) :
      A.eval c y (G.nativeRow i).lhs = A.eval c y (G.nativeRow i).rhs ↔
        (A.primitive i.2.primitive.val i.2.index).run (fun j => y (η j)) =
        (G.native i.1 i.2).totalValue (namedStructure S.charts.declared S.geometry.native c A)
          (nativeStateInputs i A (fun j => y (η j))) := by
    let e := finAssignment (X := PartICoordinateInput (v := V.target i.1) k _)
      (translatedInput i) (fun a =>
        (V.component i.1 (inputOccurrence i a)).term (fun j => .variable (η ⟨a,j⟩)))
    have inputs : e.map (evalPartICoordinateInput c A y) = nativeStateInputs i A (fun j => y (η j)) := by
      apply (finAssignmentEquiv (translatedInput i)).symm.injective
      funext a j
      change A.eval c y (e (finVar (translatedInput i) a) j) =
        nativeStateInputs i A (fun j => y (η j)) (finVar (translatedInput i) a) j
      unfold nativeStateInputs
      dsimp only [e]
      rw [finAssignment_finVar, finAssignment_finVar, ComponentAt.term_eval]
      rfl
    have compiled := eval_buildNamedTerm c A y (G.native i.1 i.2) e
    change A.eval c y (buildNamedTerm (G.native i.1 i.2) e) = _ at compiled
    change ((A.primitive i.2.primitive.val i.2.index).run (fun j => y (η j)) =
        A.eval c y (buildNamedTerm (G.native i.1 i.2) e)) ↔ _
    rw [compiled, inputs]
  constructor
  · intro h T _ _ x
    have square := (atInput T (fun j => x (η.symm j))).mp (h T _)
    have args : (fun j => x (η.symm (η j))) = x := funext fun j => congrArg x (η.symm_apply_apply j)
    simpa only [args] using square
  · intro h T _ _ y
    exact (atInput T y).mpr (h T (fun j => y (η j)))

/-- Append native component preservation to all named Law and coordinate
conditions of the very same candidate. -/
def presentation : Presentation V.signature k :=
  S.presentation.appendEquations G.nativeRow

/-- The actual native residuals are precisely the scalar preservation squares. -/
theorem semantic_iff (c : k →+* R) (A : SemanticData V.signature R) :
    SemanticAdmissible G.presentation c A ↔
      SemanticAdmissible S.presentation c A ∧ ∀ i, G.NativeSquare i c A := by
  rw [presentation, Presentation.semanticAdmissible_append_iff]
  exact and_congr_right fun _ => forall_congr' fun i => G.nativeRow_iff i c A

/-- Read the same candidate on the named Law side of the display. -/
def lawCandidate (c : k →+* R) (A : SemanticObject G.presentation c) :
    SemanticObject S.presentation c :=
  ⟨A.val, ((G.semantic_iff c A.val).mp A.property).1⟩

/-- The candidate model satisfies the full named theory at its vertex,
over the chosen arbitrary test algebra. -/
def modelAt (c : k →+* R) (A : SemanticObject G.presentation c) (v : Fin V.vertexCount) :
    SHIGURE.Model (S.namedTheory v) :=
  S.modelAt (T := T) c (G.lawCandidate c A) v

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.GeneratorTerms
