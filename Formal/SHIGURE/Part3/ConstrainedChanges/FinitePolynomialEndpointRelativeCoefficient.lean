import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineLociPoints
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointRelativeReadout

/-! # Coefficient change of the relative native endpoint identification

The point transport maps the candidate coefficient point and the original
endpoint coordinates directly. The original relative point equivalence
reads the full native isomorphism through this transport. The two model
equalities reindex preservation while keeping the underlying state family.
-/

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

/-- Use the chosen vertex's empty relation type from the polynomial data of Definition 8.5 when
changing a relative point's state map. -/
local instance coefficientRelationEmpty : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v
/-- The total operations of Definition 8.5 leave no partial symbols to interpret when extending the
chart's forward map. -/
local instance coefficientPartialEmpty : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v
/-- Take natural models of the total vertex theory over the source algebra to read the forward map
before base change in Corollary 8.9. -/
local instance coefficientSourceCategory : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
  @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)
/-- Over the target algebra, use the same vertex model category to compare the forward map with its
scalar extension in Corollary 8.9. -/
local instance coefficientTargetCategory : Category.{u+1,u+1} (NaturalModels U (P.theory v)) :=
  @NaturalModels.instCategory U inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)

variable (b : S →ₐ[R] U) (f : BaseRing (R := R) P →ₐ[R] S)

/-- The chart of the original relative native identification uses the
coefficient map induced by postcomposing its original candidate point. -/
def relativeCoefficientPoint (x : RelativePoint P v n B f) :
    RelativePoint P v n B (b.comp f) := by
  let A := BaseRing (R := R) P
  letI : Algebra A S := f.toRingHom.toAlgebra
  letI : Algebra A U := (b.comp f).toRingHom.toAlgebra
  let g : S →ₐ[A] U := ⟨b.toRingHom, fun _ => rfl⟩
  exact (chart (R := R) P v n B).mapPoint g x

omit [Algebra k S] [Algebra k U] [IsScalarTower k R S] [IsScalarTower k R U] in
/-- The coefficient action on the raw chart's forward state is checked
before reindexing the source and target models. -/
private theorem relativeCoefficientPoint_raw_hom (x : RelativePoint P v n B f) :
    letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
    letI : Algebra (BaseRing (R := R) P) U := (b.comp f).toRingHom.toAlgebra
    (pointIso P v n B (relativeCoefficientPoint P v n B b f x)).hom.val =
      (pointIso P v n B x).hom.val.semanticBaseChange b.toRingHom := by
  let A := BaseRing (R := R) P
  letI : Algebra A S := f.toRingHom.toAlgebra
  letI : Algebra A U := (b.comp f).toRingHom.toAlgebra
  let g : S →ₐ[A] U := ⟨b.toRingHom, fun _ => rfl⟩
  apply NaturalLinearStateFamily.matrices_injective
  exact (pointIso_hom_coefficient_natural P v n B g x).trans
    ((NaturalModels.coefficientChange_map_matrices (P.theory v) g.toRingHom
      (pointIso P v n B x).hom).trans
      ((pointIso P v n B x).hom.val.matrices_semanticBaseChange b.toRingHom).symm)

/-- The full native forward state family read from the new chart point is
the scalar restriction of the original one on every test algebra. -/
theorem relativePointEquiv_hom_coefficient (x : RelativePoint P v n B f) :
    (relativePointEquiv P v n B (b.comp f) (relativeCoefficientPoint P v n B b f x)).hom.val =
      (relativePointEquiv P v n B f x).hom.val.semanticBaseChange b.toRingHom := by
  let changeState (H : NaturalLinearStateFamily S id (P.rank v) n) :=
    H.semanticBaseChange b.toRingHom
  exact (relativePointEquiv_hom_val P v n B (b.comp f)
    (relativeCoefficientPoint P v n B b f x)).trans
      ((relativeCoefficientPoint_raw_hom P v n B b f x).trans
        (congrArg changeState (relativePointEquiv_hom_val P v n B f x).symm))

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
