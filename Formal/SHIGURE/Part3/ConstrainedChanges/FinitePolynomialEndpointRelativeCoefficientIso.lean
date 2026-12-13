import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointRelativeCoefficient

/-! # Coefficient transport of the complete original relative endpoint isomorphism -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine FinitePolynomialEndpointEvaluation

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra R S] [Algebra R U] [Algebra k S] [Algebra k U]
  [IsScalarTower k R S] [IsScalarTower k R U]
  (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
  (n : (P.signature v).SortType → ℕ) (B : NaturalModel R (P.theory v) n)

/-- Use the relation-free signature supplied by Definition 8.5 when identifying the candidate model
at the postcomposed point. -/
local instance mappedRelationEmpty : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v
/-- The absence of partial symbols at the vertex in Definition 8.5 permits transport of the entire
relative model isomorphism. -/
local instance mappedPartialEmpty : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v
/-- Form the original identification in the total vertex theory's natural model category over the
source algebra for Corollary 8.9. -/
local instance mappedSourceCategory : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
  @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)
/-- Compose the transported identification with both model equalities over the target algebra to
test naturality in Corollary 8.9. -/
local instance mappedTargetCategory : Category.{u+1,u+1} (NaturalModels U (P.theory v)) :=
  @NaturalModels.instCategory U inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)

variable (b : S →ₐ[R] U) (f : BaseRing (R := R) P →ₐ[R] S)

/-- Coefficient change of the original source model gives the vertex of the
candidate at the postcomposed coefficient point. -/
theorem relativeCoefficientSourceSame :
    ((semanticPointEquiv (R := R) P f).models v).baseChange b.toRingHom =
      (semanticPointEquiv (R := R) P (b.comp f)).models v :=
  (ringPointSemanticEquiv_models_natural P (b.restrictScalars k)
    (ringPointEquiv (R := R) P f) v).symm

omit [Algebra k R] [Algebra k S] [Algebra k U] [IsScalarTower k R S] [IsScalarTower k R U] in
/-- Coefficient change of the same fixed model, first to S and then along
the test map, equals the direct change from R to U. -/
theorem relativeCoefficientTargetSame :
    (B.baseChange (algebraMap R S)).baseChange b.toRingHom = B.baseChange (algebraMap R U) := by
  rw [NaturalModel.baseChange_comp B]
  exact congrArg B.baseChange (RingHom.ext fun r => b.commutes r)

/-- The relative chart point equivalence commutes with the native coefficient
functor on the entire endpoint isomorphism, after the original source and
fixed-target model equalities. In particular the inverse identification is
the inverse of this same transported native isomorphism. -/
theorem relativePointEquiv_coefficient (x : RelativePoint P v n B f) :
    relativePointEquiv P v n B (b.comp f) (relativeCoefficientPoint P v n B b f x) =
      modelIsoReindex
        (((semanticPointEquiv (R := R) P f).models v).baseChange b.toRingHom)
        ((semanticPointEquiv (R := R) P (b.comp f)).models v)
        ((B.baseChange (algebraMap R S)).baseChange b.toRingHom)
        (B.baseChange (algebraMap R U))
        (relativeCoefficientSourceSame P v b f) (relativeCoefficientTargetSame P v n B b)
        ((NaturalModels.coefficientChange (P.theory v) b.toRingHom).mapIso
          (relativePointEquiv P v n B f x)) := by
  apply Iso.ext
  apply Subtype.ext
  exact relativePointEquiv_hom_coefficient P v n B b f x

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
