import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclField
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientMapPullback

/-! # Conjugating polynomial declarations in Theorem 10.3

## Implementation notes

The conjugation formula of Section 10.1 acts on the entire natural map.
This lets us check preservation on every test scheme. Working in a chosen
frame would require a separate proof that the transported values agree on
overlaps. Chapter 7 supplies the degree bound for this linear transport.
-/

noncomputable section
namespace SHIGURE.PolyDecl
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields

universe u
variable {S : Scheme.{u}}

namespace Bounded

variable {I O J Q : S.Modules} {n : ℕ} (v : Bounded I O n) (i : I ≅ J) (o : O ≅ Q)
  (hI : IsFiniteLocallyFreeModule I) (hJ : IsFiniteLocallyFreeModule J)
  (hO : IsFiniteLocallyFreeModule O) (hQ : IsFiniteLocallyFreeModule Q)

/-- Transport one operation of Setting 10.1 between finite locally free carriers,
retaining its original degree bound. -/
def transport : Bounded J Q n :=
  ⟨((SheafNaturalMap.ofModuleHom i.inv).comp v.val).comp (SheafNaturalMap.ofModuleHom o.hom),
    HasSheafDegreeLE.linearTransport i.inv o.hom hI hJ hO hQ n v.property⟩

/-- Evaluate the conjugation formula of Theorem 10.3 at any point of the new input. -/
theorem transport_app (T : Scheme.{u}) (p : T ⟶ S) (x : ModulePoint J p) :
    (transport v i o hI hJ hO hQ).val.app T p x =
      v.val.app T p (x ≫ (Scheme.Modules.pullback p).map i.inv) ≫
        (Scheme.Modules.pullback p).map o.hom := rfl

/-- The forward comparison in Theorem 10.3 cancels the inverse input on every test. -/
theorem square_transport_hom :
    Square v (transport v i o hI hJ hO hQ) i.hom o.hom := by
  intro T p x
  rw [transport_app, Category.assoc, Iso.map_hom_inv_id, Category.comp_id]

/-- The reverse comparison in Theorem 10.3 cancels the forward output on every test. -/
theorem square_transport_inv :
    Square (transport v i o hI hJ hO hQ) v i.inv o.inv := by
  intro T p x
  rw [transport_app, Category.assoc, Iso.map_hom_inv_id, Category.comp_id]

end Bounded

/-- The input functor of Setting 10.1 preserves finite local freeness for every profile. -/
theorem inputs_finiteLocallyFree {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    (Γ : List (SortName U)) (X : SortName U → Bundle S) :
    IsFiniteLocallyFreeModule ((inputs S Γ).obj X) :=
  polynomialInputModule_finiteLocallyFree (fun s => (X s).obj) Γ (fun s => (X s).property)

/-- Theorem 10.3 transports each total operation or quantity along the chosen
sort isomorphisms, with one input map per occurrence of a sort. -/
def polynomialChange (S : Scheme.{u}) {P : PrimitivePresentation.{u}} (d : Declaration P)
    (a : Arity (SortName (scope d))) (n : ℕ) : Change (polynomial S d a n) where
  move {X Y} e v :=
    Bounded.transport v ((inputs S a.inputs).mapIso (slotsIso e))
      ((output S a.output).mapIso (slotsIso e))
      (inputs_finiteLocallyFree a.inputs (slots X)) (inputs_finiteLocallyFree a.inputs (slots Y))
      (slots X a.output).property (slots Y a.output).property
  forward {X Y} e v :=
    Bounded.square_transport_hom v ((inputs S a.inputs).mapIso (slotsIso e))
      ((output S a.output).mapIso (slotsIso e))
      (inputs_finiteLocallyFree a.inputs (slots X)) (inputs_finiteLocallyFree a.inputs (slots Y))
      (slots X a.output).property (slots Y a.output).property
  backward {X Y} e v :=
    Bounded.square_transport_inv v ((inputs S a.inputs).mapIso (slotsIso e))
      ((output S a.output).mapIso (slotsIso e))
      (inputs_finiteLocallyFree a.inputs (slots X)) (inputs_finiteLocallyFree a.inputs (slots Y))
      (slots X a.output).property (slots Y a.output).property

end SHIGURE.PolyDecl
