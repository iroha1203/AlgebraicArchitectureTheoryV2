import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverC2Counit
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeHomAtlas

/-! # The original whole mixed generator on the same two C2 vertices -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations

variable {σ τ : Signature.{u}} [IsEmpty σ.Rel] [IsEmpty σ.Partial] [IsEmpty τ.Rel] [IsEmpty τ.Partial]
    {I J : Type u} (L : I → ActualPolynomialEquation σ) (K : J → ActualPolynomialEquation τ)
    (m : σ.SortType → ℕ) (n : τ.SortType → ℕ)
    (d : SheafPolynomialDegreeBounds σ) (e : SheafPolynomialDegreeBounds τ)
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (M : SheafPolynomialModel X (equationTheory L) m d)
    (N : SheafPolynomialModel X (equationTheory K) n e)
    (a : Interpretation (equationTheory L) (equationTheory K)) (H : SheafPolynomialChange a M N)

/-- The effective mixed H is the actual independently given mixed H
conjugated by the two original C2 counits. -/
theorem actualC2MixedRecovery
    (compatible : PolynomialMixedCompatible L K m n d e cover
      (actualVertexDatum L m d cover M) (actualVertexDatum K n e cover N) a
      (fun r => H.pullback (cover.f r))) :
    polynomialMixedDescendedChange L K m n d e cover
      (actualVertexDatum L m d cover M) (actualVertexDatum K n e cover N) a
      (fun r => H.pullback (cover.f r)) compatible =
    SheafPolynomialChange.conjugateByModelIso
      (actualC2Counit L m d cover M) (actualC2Counit K n e cover N) H := by
  let D := actualVertexDatum L m d cover M
  let E := actualVertexDatum K n e cover N
  let src := actualC2Counit L m d cover M
  let tgt := actualC2Counit K n e cover N
  symm
  apply polynomialMixedDescendedChange_unique L K m n d e cover D E a
    (fun r => H.pullback (cover.f r)) compatible
  intro r s
  let t := a.onSort s
  let f := cover.f r
  let h := (Scheme.Modules.pullback f).map (H.onSort s)
  have source := congrArg (fun p => p.hom.onSort s) (actualC2Counit_pullback L m d cover M r)
  have target := congrArg (fun p => p.inv.onSort t) (actualC2Counit_pullback K n e cover N r)
  change (Scheme.Modules.pullback f).map (src.hom.onSort s) =
    (polynomialDescendedLocalModelIso L m d cover D r).hom.onSort s at source
  change (Scheme.Modules.pullback f).map (tgt.inv.onSort t) =
    (polynomialDescendedLocalModelIso K n e cover E r).inv.onSort t at target
  rw [SheafPolynomialChange.conjugateByModelIso_onSort, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, polynomialMixedNormalizedLocalChange_onSort]
  exact congrArg₂ (fun b c => b ≫ h ≫ c) source target

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
