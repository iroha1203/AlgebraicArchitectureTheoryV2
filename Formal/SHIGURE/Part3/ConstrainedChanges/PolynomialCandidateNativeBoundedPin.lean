import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinFunctor
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode

/-! # The original bounded endpoint acts on the same actual module pin -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges
open LocallyFreePolynomialModels

variable {X : Scheme.{u}} {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e)
    (a : Interpretation S T) (α : S ≅ T) (ha : Theory.ofInterpretation a = α.hom)
    (c : SheafPolynomialEndpointIso a A B)
    {M : X.Modules} (s : S.signature.SortType) (p : M ⟶ A.str.carrier s)

/-- The mode endpoint comparison moves the complete original pin along
its actual interpreted carrier isomorphism. -/
theorem map_boundedModeEndpoint :
    map M (boundedModeEndpoint a α ha A B c).toHom ⟨s, p⟩ =
      ⟨a.onSort s, p ≫ (c.onSort s).hom⟩ := by
  rcases α with ⟨f, g, fg, gf⟩
  change Theory.ofInterpretation a = f at ha
  cases ha
  let iso : S ≅ T := ⟨Theory.ofInterpretation a, g, fg, gf⟩
  let h := (boundedModeEndpointStateEquiv a iso rfl A B c).hom
  have forwards : h.onSort s = (c.onSort s).hom := by
    simpa only [h, iso, boundedModeEndpointStateEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
      eqToIso_refl, Iso.trans_refl] using endpointModeIsoEquiv_hom_onSort a A B c s
  change map M (A := boundedModeObject A) (B := boundedModeObject B)
    ⟨ObjectProperty.homMk (Theory.ofInterpretation a), h⟩ ⟨s, p⟩ =
    ⟨a.onSort s, p ≫ (c.onSort s).hom⟩
  have evaluated := map_representative M
    (T := (boundedModeObject A).base) (U := (boundedModeObject B).base)
    (LocallyFreePolynomialModels.ofBounded A) (LocallyFreePolynomialModels.ofBounded B) a h s p
  exact evaluated.trans (congrArg (fun u => (⟨a.onSort s, p ≫ u⟩ : Points M (boundedModeObject B))) forwards)

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
