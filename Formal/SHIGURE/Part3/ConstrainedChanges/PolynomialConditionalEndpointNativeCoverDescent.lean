import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointNativeCoverCompatibility

/-! # Effective descent at the originally specified polynomial endpoints -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges RealizationFamilies

variable {X : Scheme.{u}} {S U : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
  {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds U.signature}
  {A : SheafPolynomialModel X S m d} {F : SheafPolynomialModel X U n e}
  {a : Interpretation S U} (cover : FppfCover.{u,v} X)
  (L : ∀ i, SheafPolynomialEndpointIso a (A.pullback (cover.f i)) (F.pullback (cover.f i)))

/-- Existing effective descent reconstructs the complete endpoint between
the prescribed models and recovers every original local endpoint. -/
theorem endpointNativeCover_existsUnique (compatible : EndpointNativeCoverCompatible cover L) :
    ∃! c : SheafPolynomialEndpointIso a A F, ∀ i, c.pullback (cover.f i) = L i := by
  obtain ⟨c, reads, unique⟩ :=
    SheafPolynomialEndpointIso.existsUnique_of_fppf (A := A) (B := F) a cover L compatible.onSort
  refine ⟨c, fun i => SheafPolynomialEndpointIso.ext (funext (reads i)), ?_⟩
  intro other otherReads
  exact unique other (fun i s => congrArg (fun endpoint => endpoint.onSort s) (otherReads i))

end SHIGURE.PolynomialRealizations
