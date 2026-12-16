import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeRestriction

/-! # Exchanging both polynomial restrictions on linear maps in Definition 10.4

## Implementation notes

The equality of whole structures retains the chosen ranks
and degree bounds. Choose the comparison with the equations fixing
each bundle attached, to keep transport from unfolding the two models.
Compute its effect at each sort before proving
naturality, so no equality between proofs of the polynomial laws is
needed in a calculation with module maps.
-/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl
universe u v w t
variable {S T : Scheme.{u}} (f : T ⟶ S)
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {r : P.signature.SortType → ℕ} {b : SheafPolynomialDegreeBounds P.signature}
open SheafBridge (includeSort inclusion)
open PolySupport

/-- Keep the identity equations while constructing the transport. -/
private theorem fixed_transport {X Y : Whole r b T V} (p : X = Y) :
    ∃ e : X ≅ Y, (∀ s, HEq (e.hom.onSort s) (𝟙 (X.str.carrier s))) ∧
      (∀ s, HEq (e.inv.onSort s) (𝟙 (Y.str.carrier s))) := by
  subst Y
  exact ⟨Iso.refl _, fun _ => HEq.rfl, fun _ => HEq.rfl⟩

variable (h : V ≤ U)

/-- A comparison fixing all bundles on both sides. -/
def exchangeAt (A : Whole r b S U) :
    (reduct h A).pullback f ≅ reduct h (A.pullback f) :=
  (fixed_transport (reduct_pull f h A)).choose

/-- On each bundle the forward map is the identity. -/
theorem exchangeAt_hom (A : Whole r b S U) (s : SortName V) :
    (exchangeAt f h A).hom.onSort s =
      𝟙 ((Scheme.Modules.pullback f).obj (A.str.carrier (includeSort h s))) :=
  eq_of_heq ((fixed_transport (reduct_pull f h A)).choose_spec.1 s)

/-- The inverse map fixes the same bundle. -/
theorem exchangeAt_inv (A : Whole r b S U) (s : SortName V) :
    (exchangeAt f h A).inv.onSort s =
      𝟙 ((Scheme.Modules.pullback f).obj (A.str.carrier (includeSort h s))) :=
  eq_of_heq ((fixed_transport (reduct_pull f h A)).choose_spec.2 s)

variable (r b) in
/-- Exchange on the two functors of Theorem 10.6, natural for every linear state map. -/
def exchange :
    restriction r b S h ⋙ sheafPolynomialModelPullback f ≅
      sheafPolynomialModelPullback f ⋙ restriction r b T h := by
  refine NatIso.ofComponents (fun A => exchangeAt f h A) ?_
  intro A B m
  apply SheafPolynomialHom.ext
  funext s
  change (Scheme.Modules.pullback f).map (((restriction r b S h).map m).onSort s) ≫
      (exchangeAt f h B).hom.onSort s =
    (exchangeAt f h A).hom.onSort s ≫ ((restriction r b T h).map (m.pullback f)).onSort s
  erw [exchangeAt_hom, exchangeAt_hom, Category.id_comp, Category.comp_id,
    restriction_map, restriction_map]
  rfl

end SHIGURE.PolyBridge
