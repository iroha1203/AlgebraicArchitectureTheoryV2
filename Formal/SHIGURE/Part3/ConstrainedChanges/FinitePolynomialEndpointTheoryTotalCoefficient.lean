import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointTheoryTotalCoefficientState

/-! # Coefficient transport of the original whole endpoint identification -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory Opposite PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals PolynomialIndexedCoefficients FinitePolynomialCandidateBaseChange
  FinitePolynomialConditionalAffine Pseudofunctor.CoGrothendieck

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra R S] [Algebra R U] [Algebra k S] [Algebra k U]
  [IsScalarTower k R S] [IsScalarTower k R U]
  (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
  (a : TotalCategory (polynomialTotalSemantics R)) (τ : diagramPolynomialTheory P v ≅ a.base)

/-- Use the empty relation type of the polynomial vertex in Definition 8.5 to compare complete
endpoint identifications under base change. -/
local instance finalWholeRelationEmpty : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v
/-- The vertex has only total operations in Definition 8.5, allowing comparison of the relative and
total transports of its identification. -/
local instance finalWholePartialEmpty : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v
/-- Use the source algebra's natural model category at the polynomial vertex for the total
identification transported in Corollary 8.9. -/
local instance finalWholeSourceCategory : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
  @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)
/-- Over the target algebra, use the polynomial vertex fiber to include the source correction in the
total comparison of Corollary 8.9. -/
local instance finalWholeTargetCategory : Category.{u+1,u+1} (NaturalModels U (P.theory v)) :=
  @NaturalModels.instCategory U inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)

variable (f : BaseRing (R := R) P →ₐ[R] S)
  (x : RelativePoint P v (theoryFixedModel P v a τ).1 (theoryFixedModel P v a τ).2 f)

/-- The whole native identification read from the coefficient-changed
chart point is the original identification's actual native functor image,
normalized at the source and by the same fixed original realization. -/
theorem theoryPointTotalIso_coefficient (b : S →ₐ[R] U) :
    theoryPointTotalIso P v a τ (b.comp f)
        (relativeCoefficientPoint P v (theoryFixedModel P v a τ).1
          (theoryFixedModel P v a τ).2 b f x) =
      (ι (polynomialTotalSemantics U) (diagramPolynomialTheory P v)).mapIso
          (theorySourceCoefficientIso P v f b).symm ≪≫
        (totalFunctor b.toRingHom).mapIso (theoryPointTotalIso P v a τ f x) ≪≫
        ((fixedAtTestCoefficientIso ⟨a⟩ b).hom).iso := by
  have fixed : (ι (polynomialTotalSemantics U) a.base).mapIso
        (fixedTheoryCoefficientIso a.fiber b) = ((fixedAtTestCoefficientIso ⟨a⟩ b).hom).iso :=
    Iso.ext (fixedAtTestCoefficientIso_hom_inclusion a b).symm
  rw [theoryPointTotalIso_coefficient_state P v a τ f x b, fixed]

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
