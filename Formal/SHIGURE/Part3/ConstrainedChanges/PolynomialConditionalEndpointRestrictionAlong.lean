import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointCarrierRecovery
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedComparisonDescent

/-! # Restrict a whole external endpoint through its actual fixed-model composition iso -/

universe u v

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
  {S U : Theory.{u}} [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
  {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds U.signature}
  {A : SheafPolynomialModel Y S m d} {F : SheafPolynomialModel X U n e}
  {a : Interpretation S U}

/-- Restrict the entire original endpoint and use the actual composition
comparison for the independently prescribed fixed model. -/
def restrictEndpointAlong (c : SheafPolynomialEndpointIso a A (F.pullback f)) :
    SheafPolynomialEndpointIso a (A.pullback g) (F.pullback (g ≫ f)) :=
  SheafPolynomialEndpointIso.conjugateByModelIso (Iso.refl _)
    (F.pullbackCompIso f g).symm (c.pullback g)

/-- Express the same chart identification with the fixed target restricted twice. -/
def endpointOnIteratedFixedTarget
    (c : SheafPolynomialEndpointIso a (A.pullback g) (F.pullback (g ≫ f))) :
    SheafPolynomialEndpointIso a (A.pullback g) ((F.pullback f).pullback g) :=
  SheafPolynomialEndpointIso.conjugateByModelIso (Iso.refl _) (F.pullbackCompIso f g) c

/-- Changing back to the twice-restricted target recovers the full original pullback. -/
theorem endpointOnIteratedFixedTarget_restrict (c : SheafPolynomialEndpointIso a A (F.pullback f)) :
    endpointOnIteratedFixedTarget f g (restrictEndpointAlong f g c) = c.pullback g :=
  SheafPolynomialEndpointIso.conjugateByModelIso_symm (Iso.refl _)
    (F.pullbackCompIso f g).symm (c.pullback g)

/-- Returning to the composite target recovers the same whole chart endpoint. -/
theorem restrictEndpointAlong_iterated_hom
    (c : SheafPolynomialEndpointIso a (A.pullback g) (F.pullback (g ≫ f))) :
    SheafPolynomialEndpointIso.conjugateByModelIso (Iso.refl _)
      (F.pullbackCompIso f g).symm (endpointOnIteratedFixedTarget f g c) = c :=
  SheafPolynomialEndpointIso.conjugateByModelIso_symm (Iso.refl _) (F.pullbackCompIso f g) c

/-- A faithfully flat refinement of the original member reflects equality of
the complete original endpoint, including the inverse and preservation data. -/
theorem endpoint_eq_of_refinedRestriction (cover : FppfCover.{u,v} Y)
    {c c' : SheafPolynomialEndpointIso a A (F.pullback f)}
    (same : ∀ j, restrictEndpointAlong f (cover.f j) c = restrictEndpointAlong f (cover.f j) c') :
    c = c' :=
  endpoint_eq_of_wholePullback cover (fun j =>
    (endpointOnIteratedFixedTarget_restrict f (cover.f j) c).symm.trans
      ((congrArg (endpointOnIteratedFixedTarget f (cover.f j)) (same j)).trans
        (endpointOnIteratedFixedTarget_restrict f (cover.f j) c')))

end SHIGURE.PolynomialRealizations
