import Formal.SHIGURE.Part4.DoubleDescent.PolyGridTests

/-! # Declaration descent on the polynomial charts of Theorem 10.6

## Implementation notes

On each fppf chart, the declaration comparison retains the prescribed
ranks and degree bounds of the total polynomial model. The grid orders
the indices by declaration piece. Regroup the tested families directly
so the identification at each cell is given by evaluation. An abstract
equivalence of products would require additional comparisons of these
identifications and their transition squares.
-/

noncomputable section
namespace SHIGURE.PolyGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected PolySupport PolyBridge WholeContext.Presentation
open CoeffPairs.Nerve (DiagramRestriction)
universe u v w t a b' c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- For Definition 10.4, the declaration tests on the grid are exactly
the tests on each coefficient chart of the given cover. -/
private def groupChecked :
    (∀ a, ((wholeContext r b (C.X a)).valid K).FullSubcategory) ⥤
      (vertical C r b K).FullSubcategory where
  obj A := ⟨(groupDeclarations C r b K).obj (fun a => (A a).obj), fun a => (A a).property⟩
  map f := ObjectProperty.homMk ((groupDeclarations C r b K).map (fun a => (f a).hom))

/-- Evaluation inverts the regrouping of all compatible polynomial
maps of Definition 10.4, including noninvertible ones. -/
private def groupCheckedFullyFaithful : (groupChecked C r b K).FullyFaithful where
  preimage f := fun a => ObjectProperty.homMk ((atChart C r b K a).map f.hom)
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- In Theorem 10.6 the vertical tests recover a tested declaration
family on every coefficient chart by the same evaluation. -/
private theorem groupChecked_equiv : (groupChecked C r b K).IsEquivalence where
  faithful := (groupCheckedFullyFaithful C r b K).faithful
  full := (groupCheckedFullyFaithful C r b K).full
  essSurj := (groupChecked C r b K).essSurj_of_surj fun A =>
    ⟨fun a => ⟨(atChart C r b K a).obj A.obj, A.property a⟩, rfl⟩

/-- Compare the polynomial models of Theorem 10.6 with their reducts
on the given declaration cover at each coefficient chart. -/
def declChart : Charts C r b U ⥤ (vertical C r b K).FullSubcategory :=
  Functor.pi (fun a : C.I₀ => (wholeContext r b (C.X a)).compare K) ⋙ groupChecked C r b K

/-- Evaluation retains the declaration transitions of Definition 10.4
at the ranks and degrees prescribed by the original model. -/
theorem declChart_at (A : Charts C r b U) (a : C.I₀) :
    (atChart C r b K a).obj ((declChart C r b K).obj A).obj =
      (((wholeContext r b (C.X a)).compare K).obj (A a)).obj := rfl

/-- The declaration step of Theorem 10.6 uses single descent for
total polynomial models on every scheme in the coefficient cover. -/
theorem declChart_equiv : (declChart C r b K).IsEquivalence := by
  letI : ∀ a : C.I₀, ((wholeContext r b (C.X a)).compare K).IsEquivalence :=
    fun a => PolySupport.compare_equiv r b (C.X a) K
  letI := groupChecked_equiv C r b K
  unfold declChart
  infer_instance

end SHIGURE.PolyGrid
