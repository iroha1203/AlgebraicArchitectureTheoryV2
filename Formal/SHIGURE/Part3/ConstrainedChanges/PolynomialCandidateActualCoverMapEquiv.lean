import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverEndpointEffectivity

/-! # Equivalence of original global endpoints and local restrictions -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies PolynomialRealizations

variable {X : Scheme.{u}} {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
    (a : Interpretation S T) (cover : FppfCover.{u,v} X)

/-- Restrict the actual endpoint isomorphism and prove its original
carrier diagrams on the cover. -/
noncomputable def actualCoverEndpointRestrict (c : SheafPolynomialEndpointIso a A B) :
    ActualCoverEndpoint a cover A B :=
  ⟨fun j => c.pullback (cover.f j),
    endpointNativeCoverCompatible_of_readout cover (fun j => c.pullback (cover.f j)) c
      (fun _ => rfl)⟩

/-- The explicit local family is the original two-arrow pullback at each
member of the actual cover. -/
theorem actualCoverEndpointRestrict_apply (c : SheafPolynomialEndpointIso a A B) (j : cover.I₀) :
    (actualCoverEndpointRestrict a cover c).val j = c.pullback (cover.f j) := rfl

/-- Build the endpoint equivalence in Theorem 8.6 by applying unique fppf descent to each compatible
family over the given interpretation. -/
private theorem actualCoverEndpointRestrict_bijective :
    Function.Bijective (actualCoverEndpointRestrict (A := A) (B := B) a cover) := by
  apply (Function.bijective_iff_existsUnique _).2
  intro L
  apply (existsUnique_congr (p := fun c : SheafPolynomialEndpointIso a A B =>
    ∀ j, c.pullback (cover.f j) = L.val j) (q := fun c =>
    actualCoverEndpointRestrict a cover c = L) (fun c => ?_)).1
    (actualCoverEndpoint_existsUnique a cover L)
  exact ⟨fun h => Subtype.ext (funext h),
    fun h j => congrArg (fun family : ActualCoverEndpoint a cover A B => family.val j) h⟩

/-- Pullback and effective descent recover the whole endpoint isomorphism
in both directions, with all primitive graphs and both carrier arrows. -/
noncomputable def actualCoverEndpointEquiv :
    SheafPolynomialEndpointIso a A B ≃ ActualCoverEndpoint a cover A B :=
  Equiv.ofBijective _ (actualCoverEndpointRestrict_bijective (A := A) (B := B) a cover)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
