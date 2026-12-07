import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangePullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedComparisonDescent

/-! # Normalize an external endpoint by the actual source counit -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies SemanticChanges

section SourceConjugation

variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
  {A A' : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
  {a : Interpretation S T} (sourceIso : A ≅ A') (c : SheafPolynomialEndpointIso a A' B)

/-- Normalize the source of an external identification and keep the fixed target. -/
def conjugateFixedEndpointSource : SheafPolynomialEndpointIso a A B :=
  SheafPolynomialEndpointIso.conjugateByModelIso sourceIso (Iso.refl B) c

/-- The whole carrier isomorphism keeps the original source counit and endpoint maps. -/
theorem conjugateFixedEndpointSource_hom (s : S.signature.SortType) :
    ((conjugateFixedEndpointSource sourceIso c).onSort s).hom =
      sourceIso.hom.onSort s ≫ (c.onSort s).hom := by
  simp only [conjugateFixedEndpointSource, SheafPolynomialEndpointIso.conjugateByModelIso_onSort,
    Iso.trans_hom, Functor.mapIso_refl, Iso.refl_symm, Iso.refl_hom, Functor.mapIso_hom]
  change sourceIso.hom.onSort s ≫ (c.onSort s).hom ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- Undoing the actual source counit recovers the complete endpoint isomorphism. -/
theorem conjugateFixedEndpointSource_inverse :
    conjugateFixedEndpointSource sourceIso.symm (conjugateFixedEndpointSource sourceIso c) = c :=
  SheafPolynomialEndpointIso.conjugateByModelIso_symm sourceIso (Iso.refl B) c

end SourceConjugation

section FixedEndpoint

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {fixedRank : U.signature.SortType → ℕ} {fixedBounds : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U fixedRank fixedBounds)
  (a : Interpretation (equationTheory E) U)
  (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))

/-- Express each original complete identification on the actual generated
global model's restriction, through its effective descent counit. -/
def polynomialNormalizedFixedEndpoint (r : cover.I₀) :
    SheafPolynomialEndpointIso a
      ((polynomialDescendedModel E rank d cover D).pullback (cover.f r)) (F.pullback (cover.f r)) :=
  conjugateFixedEndpointSource (polynomialDescendedLocalModelIso E rank d cover D r) (L r)

/-- The source normalization retains the actual carrier counit and original endpoint. -/
theorem polynomialNormalizedFixedEndpoint_hom (r : cover.I₀) (s : sig.SortType) :
    ((polynomialNormalizedFixedEndpoint E rank d cover D F a L r).onSort s).hom =
      (polynomialDescendedLocalCarrierIso E rank d cover D r s).hom ≫ ((L r).onSort s).hom :=
  (conjugateFixedEndpointSource_hom (polynomialDescendedLocalModelIso E rank d cover D r) (L r) s).trans
    (congrArg (fun h => h ≫ ((L r).onSort s).hom)
      (polynomialDescendedLocalModelIso_onSort E rank d cover D r s))

/-- Undo the actual counit to recover the given local whole identification. -/
theorem polynomialFixedEndpoint_recovers
    (c : SheafPolynomialEndpointIso a (polynomialDescendedModel E rank d cover D) F)
    (recovery : ∀ r, c.pullback (cover.f r) = polynomialNormalizedFixedEndpoint E rank d cover D F a L r)
    (r : cover.I₀) :
    SheafPolynomialEndpointIso.conjugateByModelIso
      (polynomialDescendedLocalModelIso E rank d cover D r).symm (Iso.refl _).symm
      (c.pullback (cover.f r)) = L r := by
  rw [recovery r]
  exact conjugateFixedEndpointSource_inverse (polynomialDescendedLocalModelIso E rank d cover D r) (L r)

end FixedEndpoint
end SHIGURE.PolynomialRealizations
