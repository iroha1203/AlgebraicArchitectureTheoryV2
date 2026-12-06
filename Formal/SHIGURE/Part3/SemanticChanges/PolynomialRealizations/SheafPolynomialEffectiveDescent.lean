import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescendedModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentComparison

/-! # The actual effective polynomial descent equivalence

The independent recovered model and its actual primitive-preserving local
isomorphisms supply essential surjectivity. Combined with all-arrow full
faithfulness, they give the original pseudofunctor's comparison equivalence.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open RealizationFamilies

section EquationalModels

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)

/-- The actual recovering model isomorphisms commute with every original transition on every overlap test. -/
private theorem polynomialDescendedLocalModelIso_comm {Y : Scheme.{u}}
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (sheafPolynomialModelPullback p).map (polynomialDescendedLocalModelIso E rank d cover D i).hom ≫
        D.hom q p r hp hr =
      (((fppfPolynomialComparison (equationTheory E) rank d cover).obj
        (polynomialDescendedModel E rank d cover D)).hom q p r hp hr) ≫
        (sheafPolynomialModelPullback r).map (polynomialDescendedLocalModelIso E rank d cover D j).hom := by
  apply SheafPolynomialHom.ext
  funext s
  change (Scheme.Modules.pullback p).map (polynomialDescendedLocalCarrierIso E rank d cover D i s).hom ≫
      (D.hom q p r hp hr).onSort s =
    ((((fppfPolynomialComparison (equationTheory E) rank d cover).obj
      (polynomialDescendedModel E rank d cover D)).hom q p r hp hr).onSort s) ≫
      (Scheme.Modules.pullback r).map (polynomialDescendedLocalCarrierIso E rank d cover D j s).hom
  rw [polynomialComparison_hom_onSort, canonicalModuleTransition_eq_composition]
  simpa only [Category.assoc] using
    polynomialDescendedLocalCarrierIso_comm E rank d cover D q p r hp hr s

/-- The recovered global model recovers the original entire descent datum through the actual comparison. -/
def polynomialDescendedComparisonIso :
    (fppfPolynomialComparison (equationTheory E) rank d cover).obj
      (polynomialDescendedModel E rank d cover D) ≅ D :=
  DescentData.isoMk (polynomialDescendedLocalModelIso E rank d cover D) (by
    intro Y q i j p r hp hr
    exact polynomialDescendedLocalModelIso_comm E rank d cover D q p r hp hr)

/-- Whole descent-data recovery reads every original local carrier counit, without forgetting any transition. -/
theorem polynomialDescendedComparisonIso_onSort (i : cover.I₀) (s : sig.SortType) :
    ((polynomialDescendedComparisonIso E rank d cover D).hom.hom i).onSort s =
      (polynomialDescendedLocalCarrierIso E rank d cover D i s).hom := rfl

/-- Every original object is in the essential image of the actual polynomial comparison. -/
theorem fppfPolynomialComparison_essSurj :
    (fppfPolynomialComparison (equationTheory E) rank d cover).EssSurj where
  mem_essImage D' := ⟨polynomialDescendedModel E rank d cover D',
    ⟨polynomialDescendedComparisonIso E rank d cover D'⟩⟩

/-- Effective descent holds for all original equational polynomial objects and all linear model arrows. -/
theorem fppfPolynomialComparison_isEquivalence :
    (fppfPolynomialComparison (equationTheory E) rank d cover).IsEquivalence := by
  let ff := fppfPolynomialComparison_fullyFaithful (equationTheory E) rank d cover
  exact ⟨ff.faithful, ff.full, fppfPolynomialComparison_essSurj E rank d cover⟩

/-- The actual polynomial comparison, as an equivalence retaining the original descent category. -/
def fppfPolynomialComparisonEquivalence :
    SheafPolynomialModel X (equationTheory E) rank d ≌
      FppfPolynomialDescentData (equationTheory E) rank d cover := by
  letI := fppfPolynomialComparison_isEquivalence E rank d cover
  exact (fppfPolynomialComparison (equationTheory E) rank d cover).asEquivalence

/-- Every whole global arrow restricts to its original local pulled arrow under the actual equivalence functor. -/
theorem fppfPolynomialComparisonEquivalence_map
    {A B : SheafPolynomialModel X (equationTheory E) rank d} (H : A ⟶ B) (i : cover.I₀) :
    (((fppfPolynomialComparisonEquivalence E rank d cover).functor.map H).hom i) =
      H.pullback (cover.f i) := rfl

/-- Zariski specialization uses the original open family as an actual fppf family. -/
theorem zariskiPolynomialComparison_isEquivalence (opens : Scheme.OpenCover.{v} X) :
    ((sheafPolynomialModelsPseudofunctor (equationTheory E) rank d).toDescentData opens.f).IsEquivalence := by
  let fppf : FppfCover.{u,v} X := opens.changeProp (fun i => by
    letI : IsOpenImmersion (opens.f i) := opens.map_prop i
    exact ⟨inferInstanceAs (Flat (opens.f i)),
      inferInstanceAs (LocallyOfFinitePresentation (opens.f i))⟩)
  exact fppfPolynomialComparison_isEquivalence E rank d fppf

/-- The original Zariski comparison retains all objects, all maps and the original open-cover transitions. -/
def zariskiPolynomialComparisonEquivalence (opens : Scheme.OpenCover.{v} X) :
    SheafPolynomialModel X (equationTheory E) rank d ≌
      (sheafPolynomialModelsPseudofunctor (equationTheory E) rank d).DescentData opens.f := by
  letI := zariskiPolynomialComparison_isEquivalence E rank d opens
  exact ((sheafPolynomialModelsPseudofunctor (equationTheory E) rank d).toDescentData opens.f).asEquivalence

end EquationalModels

end SHIGURE.PolynomialRealizations
