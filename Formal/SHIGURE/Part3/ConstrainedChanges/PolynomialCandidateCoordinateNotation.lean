import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalWordPreservation

/-! # Eliminate a fixed coordinate round trip before interpreting the original word

A fixed-coordinate expression may display a vector term by reading all its
coordinates and immediately assembling them. The same written coefficient
rows and independent values arise from the original typed term inside the
round trip. A display may insert this notation at any chosen replacements,
including when the read and assembly operations are absent from the original
language. The actual word uses the original term and its original derivations.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE
variable {V : VertexSignatures} {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra R T]

/-- Display the original replacement in its fixed output coordinates. This
is notation for the original term, including any strict bindings it contains. -/
def Replacement.coordinateRoundTrip {i : V.PreservationIndex} (p : V.Replacement k i)
    (fixed : V.signature.fixedSort (V.onSort i.1 (V.sourceOutput i)).val) : V.Replacement k i :=
  let s := V.onSort i.1 (V.sourceOutput i)
  let scalars : Fin (V.rank s.val) → V.PartISort (V.target i.1) := fun _ => none
  .original (partIApplyBuiltin (.vectorOfCoordinates s fixed)
    (finAssignment scalars (fun j => partIApplyBuiltin (.coordinate s fixed j)
      (.cons p.toPartI .empty))))

/-- Evaluation of the coordinate notation is evaluation of the actual original
inner term on the same assignment, over every coefficient algebra. -/
theorem Replacement.coordinateRoundTrip_totalValue {i : V.PreservationIndex} (p : V.Replacement k i)
    (fixed : V.signature.fixedSort (V.onSort i.1 (V.sourceOutput i)).val)
    (c : k →+* R) (A : SemanticData V.signature R)
    (e : Assignment (V.partICarrier (V.target i.1) T) (finContext (V.translatedInput i))) :
    (p.coordinateRoundTrip fixed).toPartI.totalValue (partIStructure c A) e =
      p.toPartI.totalValue (partIStructure c A) e := by
  let s := V.onSort i.1 (V.sourceOutput i)
  let scalars : Fin (V.rank s.val) → V.PartISort (V.target i.1) := fun _ => none
  let args (j : Fin (V.rank s.val)) :=
    partIApplyBuiltin (k := k) (.coordinate s fixed j) (.cons p.toPartI .empty)
  funext j
  change ((finAssignment scalars args) (finVar scalars j)).totalValue (partIStructure c A) e =
    p.toPartI.totalValue (partIStructure c A) e j
  rw [finAssignment_finVar]; rfl

/-- The independent value of a replacement is unchanged by writing the
coordinate round trip. This uses the actual Part I evaluation bridge. -/
theorem Replacement.coordinateRoundTrip_value {i : V.PreservationIndex} (p : V.Replacement k i)
    (fixed : V.signature.fixedSort (V.onSort i.1 (V.sourceOutput i)).val)
    (c : k →+* R) (A : SemanticData V.signature R)
    (x : ∀ a, Fin (V.rank (V.onSort i.1 (V.sourceInput i a)).val) → T) :
    (p.coordinateRoundTrip fixed).value c A x = p.value c A x := by
  let Γ := V.translatedInput i
  let e : Assignment (V.partICarrier (V.target i.1) T) (finContext Γ) := finAssignment Γ x
  have inputs : partIInputs (Γ := fun a => V.onSort i.1 (V.sourceInput i a)) e = x :=
    funext (finAssignment_finVar (X := V.partICarrier (V.target i.1) T) Γ x)
  have written := (p.coordinateRoundTrip fixed).toPartI_value c A e
  have original := p.toPartI_value c A e
  rw [inputs] at written original
  exact written.symm.trans ((p.coordinateRoundTrip_totalValue fixed c A e).trans original)

/-- Assembly reads the compiled components of the same original term.
Consequently the coefficient compiler emits the original coordinate
expressions even before evaluating any candidate. -/
theorem Replacement.coordinateRoundTrip_build {i : V.PreservationIndex} (p : V.Replacement k i)
    (fixed : V.signature.fixedSort (V.onSort i.1 (V.sourceOutput i)).val) {n : ℕ}
    (e : Assignment (PartICoordinateInput (v := V.target i.1) k n) (finContext (V.translatedInput i))) :
    buildPartITerm (p.coordinateRoundTrip fixed).toPartI e = buildPartITerm p.toPartI e := by
  let s := V.onSort i.1 (V.sourceOutput i)
  let scalars : Fin (V.rank s.val) → V.PartISort (V.target i.1) := fun _ => none
  let args (j : Fin (V.rank s.val)) :=
    partIApplyBuiltin (k := k) (.coordinate s fixed j) (.cons p.toPartI .empty)
  funext j
  change buildPartITerm ((finAssignment scalars args) (finVar scalars j)) e =
    buildPartITerm p.toPartI e j
  rw [finAssignment_finVar]; rfl

/-- Insert coordinate notation at the chosen fixed-output replacements. -/
def coordinateRoundTripTranslations (tr : V.PolynomialTranslation k)
    (chosen : V.PreservationIndex → Prop)
    (fixed : ∀ i, chosen i → V.signature.fixedSort (V.onSort i.1 (V.sourceOutput i)).val) :
    V.PolynomialTranslation k := by
  classical
  exact fun i => if h : chosen i then (tr i).coordinateRoundTrip (fixed i h) else tr i

/-- The coordinate notation leaves every original preservation residual
unchanged as a written coefficient row. -/
theorem preservationRow_coordinateRoundTrip (tr : V.PolynomialTranslation k)
    (chosen : V.PreservationIndex → Prop)
    (fixed : ∀ i, chosen i → V.signature.fixedSort (V.onSort i.1 (V.sourceOutput i)).val) :
    V.preservationRow (coordinateRoundTripTranslations tr chosen fixed) = V.preservationRow tr := by
  classical
  funext r
  by_cases h : chosen r.1
  · simp only [preservationRow, coordinateRoundTripTranslations, dif_pos h,
      Replacement.coordinateRoundTrip_build]
  · simp only [preservationRow, coordinateRoundTripTranslations, dif_neg h]

namespace Declarations.WithAuthoredCharts

variable (L : WithAuthoredCharts V k)
variable (chosen : V.PreservationIndex → Prop)
variable (fixed : ∀ i, chosen i → V.signature.fixedSort (V.onSort i.1 (V.sourceOutput i)).val)

/-- Display the same fixed input using coordinate notation at the chosen
replacements. Its original interpretation is the interpretation of the input. -/
def coordinateRoundTripDisplay : WithAuthoredCharts V k :=
  { L with base := { L.base with
    translation := coordinateRoundTripTranslations L.base.translation chosen fixed } }

/-- The displayed notation and the original declarations have literally
the same candidate presentation and all its comparison rules. -/
theorem coordinateRoundTrip_presentation :
    (L.coordinateRoundTripDisplay chosen fixed).presentation = L.presentation := by
  let N := L.coordinateRoundTripDisplay chosen fixed
  have sameDisplay : N.base.display = L.base.display := rfl
  have sameLocal : (N.base.localLawRow : L.base.LocalLawRowIndex → _) = L.base.localLawRow := by
    funext r
    rcases r with ⟨i, j⟩ | i <;> rfl
  change N.presentation = L.presentation
  unfold presentation Declarations.presentation
  rw [sameDisplay, sameLocal]
  have rows : V.preservationRow N.base.translation = V.preservationRow L.base.translation :=
    preservationRow_coordinateRoundTrip L.base.translation chosen fixed
  rw [rows]
  rfl

/-- Read the very same candidate in the original presentation. -/
def coordinateRoundTripCandidate (c : k →+* R)
    (x : SyntaxGroupoid (PolynomialRules.presentation (L.coordinateRoundTripDisplay chosen fixed).presentation c)) :
    SyntaxGroupoid (PolynomialRules.presentation L.presentation c) :=
  cast (congrArg (fun P => SyntaxGroupoid (PolynomialRules.presentation P c))
    (L.coordinateRoundTrip_presentation chosen fixed)) x

/-- Use the original supported term and its actual interpretation to carry
a displayed candidate through any original word. The transport is along
equality of the whole generated presentation. -/
def actualWordStateMap_fromCoordinateRoundTrip (I : L.Interpreted) (c : k →+* R)
    (x : SyntaxGroupoid (PolynomialRules.presentation (L.coordinateRoundTripDisplay chosen fixed).presentation c))
    (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b) :=
  I.actualWordStateMap c (L.coordinateRoundTripCandidate chosen fixed c x) T p

/-- The candidate before and after transport along presentation equality
evaluates to the same independent semantic data. -/
def CandidateEvaluationPreserved (c : k →+* R) {P Q : Presentation V.signature k} (same : Q = P)
    (x : SyntaxGroupoid (PolynomialRules.presentation Q c)) : Prop :=
  ((PolynomialRules.actualEvaluation P c).obj
    (cast (congrArg (fun P => SyntaxGroupoid (PolynomialRules.presentation P c)) same) x)).val =
  ((PolynomialRules.actualEvaluation Q c).obj x).val

private theorem evaluation_transport (c : k →+* R) {P Q : Presentation V.signature k} (h : Q = P)
    (x : SyntaxGroupoid (PolynomialRules.presentation Q c)) :
    CandidateEvaluationPreserved (P := P) (Q := Q) c h x := by
  cases h
  rfl

/-- The original and displayed coordinate candidates have the same independent
semantic data, including all state matrices. -/
theorem coordinateRoundTripCandidate_evaluate (c : k →+* R)
    (x : SyntaxGroupoid (PolynomialRules.presentation (L.coordinateRoundTripDisplay chosen fixed).presentation c)) :
    CandidateEvaluationPreserved (P := L.presentation)
      (Q := (L.coordinateRoundTripDisplay chosen fixed).presentation) c
      (L.coordinateRoundTrip_presentation chosen fixed) x :=
  evaluation_transport (P := L.presentation)
    (Q := (L.coordinateRoundTripDisplay chosen fixed).presentation)
    c (L.coordinateRoundTrip_presentation chosen fixed) x

/-- The action of the actual original word after transport is the matrix action
of the candidate before transport, at the given sort and input. -/
def TransportedWordAction (I : L.Interpreted) (c : k →+* R)
    {Q : Presentation V.signature k} (same : Q = L.presentation)
    (x : SyntaxGroupoid (PolynomialRules.presentation Q c))
    (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b)
    (s : V.SortAt a) (value : Fin (V.rank s.val) → T) : Prop :=
  let original := cast (congrArg (fun P => SyntaxGroupoid (PolynomialRules.presentation P c)) same) x
  cast (congrArg (V.partICarrier b T) (I.wordSort p s))
    ((I.actualWordStateMap c original T p).onSort (V.vectorSort a s) value) =
    p.run ((PolynomialRules.actualEvaluation Q c).obj x).val s value

/-- The actual word state map for the transported candidate acts by the
successive matrices of the very same candidate before transport. -/
theorem actualWordStateMap_fromEqualPresentation_apply
    (I : L.Interpreted) (c : k →+* R) {Q : Presentation V.signature k} (same : Q = L.presentation)
    (x : SyntaxGroupoid (PolynomialRules.presentation Q c))
    (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b)
    (s : V.SortAt a) (value : Fin (V.rank s.val) → T) :
    L.TransportedWordAction I c (Q := Q) same x T p s value := by
  unfold TransportedWordAction
  intro original
  exact (I.actualWordStateMap_apply c original T p s value).trans
    (congrArg (fun datum => p.run datum s value)
      (evaluation_transport (P := L.presentation) (Q := Q) c same x))

/-- The displayed coordinate notation gives the original word state map
with the same displayed matrices. -/
theorem actualWordStateMap_fromCoordinateRoundTrip_apply
    (I : L.Interpreted) (c : k →+* R)
    (x : SyntaxGroupoid (PolynomialRules.presentation (L.coordinateRoundTripDisplay chosen fixed).presentation c))
    (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b)
    (s : V.SortAt a) (value : Fin (V.rank s.val) → T) :
    L.TransportedWordAction I c (Q := (L.coordinateRoundTripDisplay chosen fixed).presentation)
      (L.coordinateRoundTrip_presentation chosen fixed) x T p s value :=
  L.actualWordStateMap_fromEqualPresentation_apply I c
    (Q := (L.coordinateRoundTripDisplay chosen fixed).presentation)
    (L.coordinateRoundTrip_presentation chosen fixed) x T p s value

end Declarations.WithAuthoredCharts

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
