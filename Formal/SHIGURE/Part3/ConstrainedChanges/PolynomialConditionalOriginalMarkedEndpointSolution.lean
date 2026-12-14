import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalMarkedEndpointNativeReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointEvaluatedDescent

/-! # An original compatible endpoint family gives an evaluated solution -/

universe u v w z

noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges
open PolynomialRealizations

variable {C : Type w} [Groupoid.{z} C]
  {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] [Finite sig.SortType]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  [Finite U.signature.SortType]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e) (a : Interpretation (equationTheory E) U)

/-- Use locally free models of the given equations to compare compatible local identifications in
the Construction 8.8 fiber. -/
local instance originalEquationModeCategory :
    Category (LocallyFreePolynomialModels X (equationTheory E)) :=
  LocallyFreePolynomialModels.category (X := X) (T := equationTheory E)

local notation "Cᵣ" => sharedEndpointFrameCover E rank d cover D F
local notation "Dᵣ" => sharedEndpointRefinedData E rank d cover D F
local notation "A" => polynomialDescendedModel E rank d cover D
local notation "B" => LocallyFreePolynomialModels.interpretationPullback a
  (LocallyFreePolynomialModels.ofBounded F)

variable {P Q k : Type u} [CommRing k]

/-- Accept the prescribed loci on the actual shared affine charts of the
original endpoint family. The resulting conditional solution retains the
entire record and its original whole identification. Its evaluation on each
chart is also the polynomial on the two actual native comparison maps. -/
theorem originalMarkedEndpoint_exists_solution
    (R : C ⥤ LocallyFreePolynomialModels X (equationTheory E)) (record : C)
    (sourceIdent : R.obj record = LocallyFreePolynomialModels.ofBounded A)
    (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))
    (s : sig.SortType)
    (forward : P → EndpointScalarProbe ((A).str.carrier s) (F.str.carrier (a.onSort s)))
    (reverse : Q → EndpointScalarProbe (F.str.carrier (a.onSort s)) ((A).str.carrier s))
    (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (P ⊕ Q) k)
    (checks : PolynomialFixedEndpointPairwiseCompatible E rank d Cᵣ Dᵣ F a
      (originalEndpointFamilyOnSharedFrames E rank d cover D F a L))
    (V : ∀ i : (Cᵣ).I₀, Set Γ((Cᵣ).X i, ⊤))
    (accepts : ∀ i : (Cᵣ).I₀,
      sharedEndpointChartProbeValue E rank d cover D F a
        (originalEndpointFamilyOnSharedFrames E rank d cover D F a L) s forward reverse coeff p i ∈ V i) :
    ∃ whole : SheafPolynomialEndpointIso a A F,
      originalCoverEndpoint E rank d cover D F a whole = L ∧
        ∃ result : EvaluatedFiber
          (markedEndpointProbeEvaluation R s ((A).str.carrier s) B forward reverse coeff p)
          {value | ∀ i : (Cᵣ).I₀, ((Cᵣ).f i).appTop value ∈ V i},
          (result.fst : EndpointFiber (markedSourceEndpoint R s ((A).str.carrier s)) B) =
            boundedMarkedEndpointObj R s record sourceIdent whole ∧
            ∀ i : (Cᵣ).I₀, MvPolynomial.eval₂ (((Cᵣ).f i).appTop.hom.comp coeff)
              (nativeEndpointProbeValues whole s forward reverse ((Cᵣ).f i)) p =
              sharedEndpointChartProbeValue E rank d cover D F a
                (originalEndpointFamilyOnSharedFrames E rank d cover D F a L) s forward reverse coeff p i := by
  obtain ⟨whole, ⟨recovers, charts⟩, _⟩ :=
    originalEndpoint_existsUnique_of_sharedGeometricOverlaps_with_probe E rank d cover D F a
      L s forward reverse coeff p checks
  let endpoint := boundedMarkedEndpointObj R s record sourceIdent whole
  let evaluation := markedEndpointProbeEvaluation R s ((A).str.carrier s) B forward reverse coeff p
  let value := (evaluation.obj endpoint).as
  have actualValue := boundedMarkedEndpointProbeValue R s record sourceIdent whole forward reverse coeff p
  have member : value ∈ {value | ∀ i : (Cᵣ).I₀, ((Cᵣ).f i).appTop value ∈ V i} := by
    intro i
    change ((Cᵣ).f i).appTop
      (((markedEndpointProbeEvaluation R s ((A).str.carrier s) B forward reverse coeff p).obj endpoint).as) ∈ V i
    rw [actualValue, ← charts i]
    exact accepts i
  let result := conditionalFiberObj (markedSourceEndpoint R s ((A).str.carrier s)) B evaluation
    {value | ∀ i : (Cᵣ).I₀, ((Cᵣ).f i).appTop value ∈ V i}
    endpoint.fst endpoint.iso ⟨value, member⟩ rfl
  refine ⟨whole, recovers, result, ?_, ?_⟩
  · rfl
  · intro i
    rw [boundedMarkedEndpointNativeProbeValue R s record sourceIdent whole forward reverse coeff p ((Cᵣ).f i),
      actualValue]
    exact (charts i).symm

end SHIGURE.ConstrainedChanges
