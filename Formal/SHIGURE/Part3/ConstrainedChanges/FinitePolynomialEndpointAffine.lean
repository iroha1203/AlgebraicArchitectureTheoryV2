import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramResidualChart
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearCriterion
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCandidateBaseChange

/-! # The actual universal candidate with endpoint-identification coordinates

This first affine gate is relative to the completed original whole-candidate
coordinate ring after the arbitrary coefficient base change k-to-R. Thus all original P equations, fixed/shared declarations, parameters,
and units are retained by its universal independent semantic diagram. The new
coordinates are the entire rectangular forward and reverse endpoint matrices;
their primitive residuals and both matrix products are generated explicitly.

Implementation notes: no endpoint-equivalence certificate is an input. The
fixed model is raw original model data. A component of the external theory
isomorphism is handled by pulling that model to the endpoint theory; the
comparison of these components with all external theory isomorphisms is a
subsequent consumer, rather than a completed claim of this first gate.
Ranks may be unequal, and all constructions retain zero ranks and zero rings.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAffine

open CategoryTheory MvPolynomial PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates FinitePolynomialCandidateBaseChange

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

variable (v : P.shape.Vertex) (n : (P.signature v).SortType → ℕ)
  (B : NaturalModel R (P.theory v) n)

/-- Every original forward entry occurs, including unequal endpoint ranks. -/
abbrev ForwardSlot := Σ s : (P.signature v).SortType, Fin (n s) × Fin (P.rank v s)

/-- Every original reverse entry occurs separately, before inverse equations. -/
abbrev ReverseSlot := Σ s : (P.signature v).SortType, Fin (P.rank v s) × Fin (n s)

/-- The same full tuple carries both endpoint-identification matrices. -/
abbrev Variable := ForwardSlot P v n ⊕ ReverseSlot P v n

/-- All added coordinate slots are finite by the original finite sort family. -/
instance variableFinite : Finite (Variable P v n) := by
  unfold Variable ForwardSlot ReverseSlot
  infer_instance

/-- The added ambient ring keeps every original candidate in its coefficients.
Its coefficient semiring is explicitly the projection of the original tensor
CommRing, so polynomial types and NaturalStructure use the identical instance. -/
abbrev Ambient :=
  @MvPolynomial (Variable P v n) (BaseRing (R := R) P)
    (inferInstance : CommRing (BaseRing (R := R) P)).toCommSemiring

/-- The complete universal forward matrix, without an invertibility premise. -/
def forward : StateMatrices (Ambient (R := R) P v n) id (P.rank v) n :=
  fun s i j => X (Sum.inl ⟨s,i,j⟩)

/-- The complete universal reverse matrix is an independent coordinate array. -/
def reverse : StateMatrices (Ambient (R := R) P v n) id n (P.rank v) :=
  fun s i j => X (Sum.inr ⟨s,i,j⟩)

/-- The same universal whole diagram supplies the actual source structure. -/
def source : NaturalStructure (Ambient (R := R) P v n) (P.signature v) (P.rank v) :=
  ((universalDiagram (R := R) P).models v).val.baseChange
    (MvPolynomial.C : BaseRing (R := R) P →+* Ambient (R := R) P v n)

/-- The specified arbitrary model over R is extended from R through the
base-changed original chart ring and the same matrix-coordinate ring.
It is not required to descend to k. -/
def target : NaturalStructure (Ambient (R := R) P v n) (P.signature v) n :=
  ((B.baseChange (R' := BaseRing (R := R) P) (algebraMap R (BaseRing (R := R) P))).val).baseChange
    (MvPolynomial.C : BaseRing (R := R) P →+* Ambient (R := R) P v n)

/-- All total and quantity output components, in both directions. -/
abbrev ResidualSlot :=
  ((Σ f : (P.signature v).Total, Fin (n ((P.signature v).totalArity f).output)) ⊕
    (Σ q : (P.signature v).Quantity, Fin (n ((P.signature v).quantityArity q).output))) ⊕
  ((Σ f : (P.signature v).Total, Fin (P.rank v ((P.signature v).totalArity f).output)) ⊕
    (Σ q : (P.signature v).Quantity, Fin (P.rank v ((P.signature v).quantityArity q).output)))

/-- Original primitive finiteness suffices; no residual-degree bound is added. -/
instance residualSlotFinite : Finite (ResidualSlot P v n) := by
  unfold ResidualSlot
  infer_instance

/-- Each residual retains its whole original input-coordinate monomial type. -/
def residualVariables : ResidualSlot P v n → Type u
  | .inl (.inl ⟨f,_⟩) => InputCoordinate (P.rank v) ((P.signature v).totalArity f).inputs
  | .inl (.inr ⟨q,_⟩) => InputCoordinate (P.rank v) ((P.signature v).quantityArity q).inputs
  | .inr (.inl ⟨f,_⟩) => InputCoordinate n ((P.signature v).totalArity f).inputs
  | .inr (.inr ⟨q,_⟩) => InputCoordinate n ((P.signature v).quantityArity q).inputs

/-- The original primitive-preservation equations are generated from the
same universal source, fixed model and two full coordinate matrices. -/
def residualPolynomial (s : ResidualSlot P v n) :
    MvPolynomial (residualVariables P v n s) (Ambient (R := R) P v n) :=
  match s with
  | .inl (.inl ⟨f,j⟩) => totalStructureLinearResidual (Interpretation.identity (P.theory v))
      (source (R := R) P v n) (target (R := R) P v n B) (forward (R := R) P v n) f j
  | .inl (.inr ⟨q,j⟩) => quantityStructureLinearResidual (Interpretation.identity (P.theory v))
      (source (R := R) P v n) (target (R := R) P v n B) (forward (R := R) P v n) q j
  | .inr (.inl ⟨f,j⟩) => totalStructureLinearResidual (Interpretation.identity (P.theory v))
      (target (R := R) P v n B) (source (R := R) P v n) (reverse (R := R) P v n) f j
  | .inr (.inr ⟨q,j⟩) => quantityStructureLinearResidual (Interpretation.identity (P.theory v))
      (target (R := R) P v n B) (source (R := R) P v n) (reverse (R := R) P v n) q j

/-- Both products retain every matrix entry, including constant equations. -/
abbrev InverseSlot :=
  (Σ s : (P.signature v).SortType, Fin (P.rank v s) × Fin (P.rank v s)) ⊕
    (Σ s : (P.signature v).SortType, Fin (n s) × Fin (n s))

/-- Matrix-inverse equations form a finite family without rank equality. -/
instance inverseSlotFinite : Finite (InverseSlot P v n) := by
  unfold InverseSlot
  infer_instance

/-- The two actual inverse equations use the same forward/reverse variables. -/
def inversePolynomial : InverseSlot P v n → Ambient (R := R) P v n
  | .inl ⟨s,i,j⟩ => (∑ q : Fin (n s), reverse (R := R) P v n s i q * forward (R := R) P v n s q j) -
      (if i = j then 1 else 0)
  | .inr ⟨s,i,j⟩ => (∑ q : Fin (P.rank v s), forward (R := R) P v n s i q * reverse (R := R) P v n s q j) -
      (if i = j then 1 else 0)

/-- The actual finite union of all primitive residual supports and inverse
entries is used, preserving every original monomial condition. -/
def generators : Finset (Ambient (R := R) P v n) := by
  classical
  letI := Fintype.ofFinite (InverseSlot P v n)
  exact finitePolynomialCoefficients (residualPolynomial (R := R) P v n B) ∪
    Finset.univ.image (inversePolynomial (R := R) P v n)

/-- Every original primitive residual coefficient lies in the generated
ideal, including all monomials outside the nonzero finite supports. -/
theorem residual_coeff_mem_span (s : ResidualSlot P v n)
    (ν : residualVariables P v n s →₀ ℕ) :
    coeff ν (residualPolynomial (R := R) P v n B s) ∈
      Ideal.span (generators (R := R) P v n B : Set (Ambient (R := R) P v n)) := by
  classical
  apply (Ideal.span_mono (show
    (finitePolynomialCoefficients (residualPolynomial (R := R) P v n B) : Set (Ambient (R := R) P v n)) ⊆
      (generators (R := R) P v n B : Set (Ambient (R := R) P v n)) from
        fun g hg => Finset.mem_union.mpr (Or.inl hg)))
  exact coeff_mem_span_finitePolynomialCoefficients (residualPolynomial (R := R) P v n B) s ν

/-- The new chart numbers every original forward and reverse coordinate. -/
abbrev coordinateCount := @Fintype.card (Variable P v n) (Fintype.ofFinite (Variable P v n))

/-- Enumeration adds no restriction on the actual matrix tuple. -/
def coordinateEnumeration : Variable P v n ≃ Fin (coordinateCount P v n) := by
  classical
  letI := Fintype.ofFinite (Variable P v n)
  exact Fintype.equivFin (Variable P v n)

/-- The finite endpoint-identification chart over the full original
candidate ring. Original unit inverses are already in that coefficient ring;
additional evaluation unit variables are adjoined by PolynomialEvaluationChart. -/
def chart : PolynomialEvaluationChart (BaseRing (R := R) P) where
  coordinateCount := coordinateCount P v n
  equationCount := (generators (R := R) P v n B).card
  unitCount := 0
  equation i := rename (coordinateEnumeration P v n)
    (((generators (R := R) P v n B).equivFin.symm i).val)
  unitValue i := Fin.elim0 i

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAffine
