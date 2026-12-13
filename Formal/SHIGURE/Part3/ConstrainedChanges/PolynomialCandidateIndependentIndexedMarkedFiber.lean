import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentCanonicalIndexedPins

/-! # The marked independent Hom over each actual original index arrow -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))} {O : I → Type w}
    (J : OriginalDiagramIndex P S same)
    (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})
    (D E : Σ i, O i) (φ : D.1 ⟶ E.1)

/-- Place both lawful readings of Definition 8.5 on the common shape to form the comparison fiber
over a translation. -/
private abbrev diagrams := ofIndependentDiagrams (alignment := same) read

local notation "A" => Subtype.val (read (Sigma.fst D) (Sigma.snd D))
local notation "B" => Subtype.val (read (Sigma.fst E) (Sigma.snd E))
local notation "lawA" => Subtype.property (read (Sigma.fst D) (Sigma.snd D))
local notation "lawB" => Subtype.property (read (Sigma.fst E) (Sigma.snd E))

/-- Every original named mark occurs once at its own vertex and arity. -/
abbrev independentIndexedMarkNames :=
  Σ z : (P D.1).shape.Vertex, Σ n : ℕ,
    ((independentNamedPins J read).names n (vertexOfEq (same D.1) z)).obj D.1

/-- The corresponding full named module maps on these independent objects. -/
abbrev independentIndexedPins (name : independentIndexedMarkNames J read D) :=
  independentCanonicalIndexedPin J read φ D.2 E.2 name.1 name.2.1 name.2.2

/-- Select independent comparisons with the specified index before enforcing the named maps of
Definition 8.5. -/
private abbrev NativeIndexFiber :=
  {W : Comparison (diagrams (same := same) read) J.theory D E // W.index = φ}

/-- Use the shape alignment to recover indexed comparisons from independent whole isomorphisms over
a given arrow in Theorem 8.6. -/
private def nativeFiberEquiv :
    IndependentWholeAtIndex J.theory φ A B lawA lawB ≃ NativeIndexFiber J read D E φ :=
  (independentWholeAtIndexEquiv J.theory φ A B lawA lawB).trans
    (show _ ≃ NativeIndexFiber J read D E φ from
      { toFun := fun W => ⟨⟨φ, W.val, W.property⟩, rfl⟩
        invFun := fun W => ⟨W.val.whole, fun v => by simpa only [W.property] using W.val.vertex_base v⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun W => Subtype.ext (Comparison.ext W.property.symm rfl) })

/-- Use surjectivity of the vertex alignment to match all original pin equations with indexed
preservation in Theorem 8.6. -/
private theorem originalPins_iff_native (W : IndependentWholeAtIndex J.theory φ A B lawA lawB) :
    (∀ p, independentIndexedPinEquation J read φ D.2 E.2 (independentIndexedPins J read D E φ p) W) ↔
      PreservesNamedPins (diagrams (same := same) read) J.theory (independentNamedPins J read)
        ((nativeFiberEquiv J read D E φ) W).val := by
  constructor
  · intro h n v p
    obtain ⟨z, rfl⟩ := vertexOfEq_surjective (same D.1) v
    exact (independentCanonicalIndexedPin_iff J read φ D.2 E.2 z n p W).2 (h ⟨z, n, p⟩)
  · intro h p
    exact (independentCanonicalIndexedPin_iff J read φ D.2 E.2 p.1 p.2.1 p.2.2 W).1
      (h p.2.1 (vertexOfEq (same D.1) p.1) p.2.2)

/-- The actual native marked Hom between the independently specified objects. -/
abbrev IndependentNativeMarkedHom :=
  {W : Comparison (diagrams (same := same) read) J.theory D E //
    PreservesNamedPins (diagrams (same := same) read) J.theory (independentNamedPins J read) W}

/-- Restrict the chosen translation fiber to the comparisons preserving all independent names of
Definition 8.5. -/
private abbrev MarkedNativeIndexFiber :=
  {W : NativeIndexFiber J read D E φ //
    PreservesNamedPins (diagrams (same := same) read) J.theory (independentNamedPins J read) W.val}

/-- Interchange the fixed-index and name-preservation conditions to identify the fiber of the marked
Hom in Theorem 8.6. -/
private def reassociateMarkedFiber :
    MarkedNativeIndexFiber J read D E φ ≃ {W : IndependentNativeMarkedHom J read D E // W.val.index = φ} := by
  let atIndex (W : Comparison (diagrams (same := same) read) J.theory D E) := W.index = φ
  let marked (W : Comparison (diagrams (same := same) read) J.theory D E) :=
    PreservesNamedPins (diagrams (same := same) read) J.theory (independentNamedPins J read) W
  exact (Equiv.subtypeSubtypeEquivSubtypeInter atIndex marked).trans
    ((Equiv.subtypeEquivRight (fun _ => and_comm)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter marked atIndex).symm)

/-- All original pin equations over a given original index arrow classify
precisely the independent native comparisons preserving those original names. -/
def independentIndexedMarkedNativeFiberEquiv :=
  (Equiv.subtypeEquiv (nativeFiberEquiv J read D E φ) (originalPins_iff_native J read D E φ)).trans
    (reassociateMarkedFiber J read D E φ)

/-- All original index arrows remain in the whole marked Hom. -/
def independentIndexedNativeHomEquiv :=
  (Equiv.sigmaCongrRight (fun f => independentIndexedMarkedNativeFiberEquiv J read D E f)).trans
    (Equiv.sigmaFiberEquiv (fun W : IndependentNativeMarkedHom J read D E => W.val.index))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
