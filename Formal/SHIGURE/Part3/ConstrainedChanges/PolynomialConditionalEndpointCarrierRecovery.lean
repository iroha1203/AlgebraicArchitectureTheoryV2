import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangePullback

/-! # Whole endpoint recovery from the actually descended carrier isomorphisms -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges

variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
  {a : Interpretation S T} (cover : FppfCover.{u,v} X)
  (L : ∀ r, SheafPolynomialEndpointIso a (A.pullback (cover.f r)) (B.pullback (cover.f r)))
  (maps : ∀ s, A.str.carrier s ≅ B.str.carrier (a.onSort s))
  (recovery : ∀ r s, (Scheme.Modules.pullback (cover.f r)).mapIso (maps s) = (L r).onSort s)

/-- Give the carrier isomorphisms their actual primitive preservation by
reflecting the native graphs of the local complete identifications. -/
def endpointOfFppfCarriers : SheafPolynomialEndpointIso a A B where
  onSort := maps
  preserves := (SheafPolynomialChange.ofFppfLocal cover (fun s => (maps s).hom)
    (fun r => (L r).toChange) (fun r s => congrArg Iso.hom (recovery r s))).preserves

/-- Equality of all original carrier isomorphisms retains the entire
original local preserving identification, including its inverse. -/
theorem endpointOfFppfCarriers_recovers (r : cover.I₀) :
    (endpointOfFppfCarriers cover L maps recovery).pullback (cover.f r) = L r :=
  SheafPolynomialEndpointIso.ext (funext (recovery r))

/-- Agreement of the independent global endpoints on the given cover
detects agreement of their whole identifications. -/
theorem endpoint_eq_of_wholePullback {c c' : SheafPolynomialEndpointIso a A B}
    (same : ∀ r, c.pullback (cover.f r) = c'.pullback (cover.f r)) : c = c' := by
  have changes : c.toChange = c'.toChange :=
    SheafPolynomialChange.ext_of_fppf cover (fun r s =>
      congrArg (fun k : SheafPolynomialEndpointIso a (A.pullback (cover.f r))
        (B.pullback (cover.f r)) => (k.onSort s).hom) (same r))
  apply SheafPolynomialEndpointIso.ext
  funext s
  apply Iso.ext
  exact congrArg (fun k => k.onSort s) changes

include maps recovery

/-- The given descent of carrier isomorphisms generates a unique whole
endpoint, with the original local witnesses recovered everywhere. -/
theorem endpointOfFppfCarriers_existsUnique :
    ∃! c : SheafPolynomialEndpointIso a A B, ∀ r, c.pullback (cover.f r) = L r :=
  ⟨endpointOfFppfCarriers cover L maps recovery,
    endpointOfFppfCarriers_recovers cover L maps recovery, fun _ hc =>
      endpoint_eq_of_wholePullback cover (fun r => (hc r).trans
        (endpointOfFppfCarriers_recovers cover L maps recovery r).symm)⟩

end SHIGURE.PolynomialRealizations
