import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafTranslation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily

/-! # Proposition 7.9(4) for arithmetic Laws on supported contexts

Both context routes use the same representative of Construction 7.5.
After arbitrary scheme pullback, the tests on the original model are
precisely the composites through the new base.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory RealizationFamilies SemanticChanges DeclarationContext

variable {k : Type u} [CommRing k] {X Y : Scheme.{u}}

namespace LocallyFreePolynomialModels

/-- Proposition 7.9(4) for arbitrary coefficient change. The translated Law
on the old model is tested along every composite over the new base. -/
theorem satisfiesLaw_pullback_interpretation_iff {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (f : Y ⟶ X) (i : Interpretation S T) (A : LocallyFreePolynomialModels X T)
    (c : k →+* Γ(X, ⊤)) {Δ : List S.signature.SortType} {s : S.signature.SortType}
    (L : PolynomialLaw k S.signature Δ s) :
    ((A.interpretationPullback i).pullback f).str.SatisfiesLaw (f.appTop.hom.comp c) L ↔
      ∀ (W : Scheme.{u}) (g : W ⟶ Y),
        (A.str.arithmetic c (g ≫ f)).Satisfies (translateArithmeticLaw i L) := by
  rw [pullback_interpretation, satisfiesLaw_interpretation_iff, pullback_str]
  exact A.str.satisfiesLaw_pullback_iff c f (translateArithmeticLaw i L)

/-- Substitution API for Proposition 7.9(4). Two successive typed translations
can be read on the two actual pullbacks, in reverse order. -/
theorem satisfiesLaw_translate_twice_iff {R S T : Theory.{u}}
    [IsEmpty R.signature.Rel] [IsEmpty R.signature.Partial]
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (i : Interpretation R S) (j : Interpretation S T) (A : LocallyFreePolynomialModels X T)
    (c : k →+* Γ(X, ⊤)) {Δ : List R.signature.SortType} {s : R.signature.SortType}
    (L : PolynomialLaw k R.signature Δ s) :
    A.str.SatisfiesLaw c (translateArithmeticLaw j (translateArithmeticLaw i L)) ↔
      ((A.interpretationPullback j).interpretationPullback i).str.SatisfiesLaw c L :=
  (satisfiesLaw_interpretation_iff j A c (translateArithmeticLaw i L)).symm.trans
    (satisfiesLaw_interpretation_iff i (A.interpretationPullback j) c L).symm

end LocallyFreePolynomialModels

namespace SheafContextFamilies

open LocallyFreePolynomialModels

variable {P Q : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  {I : Interpretation P.theory Q.theory}
  {U Ub : DeclarationContext P} {V Vb : DeclarationContext Q}
  (small : SetTheory.RepresentativeSupported I U V)
  (large : SetTheory.RepresentativeSupported I Ub Vb) (hU : U ≤ Ub) (hV : V ≤ Vb)
  (A : LocallyFreePolynomialModels X (Selected.theory Vb)) (c : k →+* Γ(X, ⊤))
  {Δ : List (Selected.theory U).signature.SortType} {s : (Selected.theory U).signature.SortType}
  (L : PolynomialLaw k (Selected.theory U).signature Δ s)

/-- Read the functor square of Construction 7.5 as the object equality
needed for evaluating arithmetic Laws on the two supported restrictions. -/
private theorem supported_context_object :
    (A.interpretationPullback large.restrictedInterpretation).interpretationPullback
        (SetTheory.contextInterpretation hU) =
      (A.interpretationPullback (SetTheory.contextInterpretation hV)).interpretationPullback
        small.restrictedInterpretation := by
  have square := congrArg (fun F : LocallyFreePolynomialModels X (Selected.theory Vb) ⥤
      LocallyFreePolynomialModels X (Selected.theory U) => F.obj A)
    (supported_context_square small large hU hV)
  exact square

/-- Proposition 7.9(4) for Construction 7.5. Extending the Law by the
selected names before substitution or afterwards gives the same condition
on the original model whenever both contexts support the representative. -/
theorem satisfiesLaw_supported_context_iff :
    A.str.SatisfiesLaw c (translateArithmeticLaw large.restrictedInterpretation
      (translateArithmeticLaw (SetTheory.contextInterpretation hU) L)) ↔
    A.str.SatisfiesLaw c (translateArithmeticLaw (SetTheory.contextInterpretation hV)
      (translateArithmeticLaw small.restrictedInterpretation L)) := by
  have same := congrArg (fun B : LocallyFreePolynomialModels X (Selected.theory U) =>
    B.str.SatisfiesLaw c L) (supported_context_object small large hU hV A)
  exact (satisfiesLaw_translate_twice_iff (SetTheory.contextInterpretation hU)
    large.restrictedInterpretation A c L).trans ((Iff.of_eq same).trans
      (satisfiesLaw_translate_twice_iff small.restrictedInterpretation
        (SetTheory.contextInterpretation hV) A c L).symm)

/-- Proposition 7.9(4) with both changes at once. Pull the large interpreted
model along any scheme map and restrict its declarations. The resulting
Law is tested on the original target reduct using the small translation. -/
theorem satisfiesLaw_supported_pullback_iff (f : Y ⟶ X) :
    ((contextRestrictionFunctor hU).obj
      ((A.interpretationPullback large.restrictedInterpretation).pullback f)).str.SatisfiesLaw
        (f.appTop.hom.comp c) L ↔
      ∀ (W : Scheme.{u}) (g : W ⟶ Y),
        (((contextRestrictionFunctor hV).obj A).str.arithmetic c (g ≫ f)).Satisfies
          (translateArithmeticLaw small.restrictedInterpretation L) := by
  have square := supported_context_object small large hU hV A
  have coeff := congrArg (fun F : LocallyFreePolynomialModels X (Selected.theory Ub) ⥤
      LocallyFreePolynomialModels Y (Selected.theory U) =>
        F.obj (A.interpretationPullback large.restrictedInterpretation))
    (contextRestriction_scheme_square hU f)
  have same : (contextRestrictionFunctor hU).obj
        ((A.interpretationPullback large.restrictedInterpretation).pullback f) =
      (((contextRestrictionFunctor hV).obj A).interpretationPullback
        small.restrictedInterpretation).pullback f :=
    coeff.symm.trans (congrArg (LocallyFreePolynomialModels.pullback f) square)
  rw [same]
  exact satisfiesLaw_pullback_interpretation_iff f small.restrictedInterpretation
    ((contextRestrictionFunctor hV).obj A) c L

end SheafContextFamilies
end SHIGURE.PolynomialRealizations
