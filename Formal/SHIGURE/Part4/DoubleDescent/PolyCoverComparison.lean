import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialEffectiveDescent
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsEquivalence

/-!
# Effective descent for bounded polynomial realizations in Theorem 10.3

## Implementation notes

Keep the specified ranks and the common degree bound for each symbol
in the pseudofunctor. Its objects have locally free carriers and no
chosen bases. Use the actual polynomial equations from Proposition 7.9,
so the local and global equations are read after arbitrary base change.
-/

noncomputable section
namespace SHIGURE.PolyCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeDescent PolynomialRealizations RealizationFamilies
universe u v
variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)

/-- The fibered category of the specified bounded models, with all linear arrows. -/
abbrev models := sheafPolynomialModelsPseudofunctor (equationTheory E) rank d

/-- The original prescription on actual fiber products, without frames. -/
abbrev Data := CoeffPairs.Data (models E rank d) cover.f

/-- Pullback of polynomial realizations and their state morphisms. -/
abbrev comparison := CoeffPairs.comparison (models E rank d) cover.f

/-- Proposition 7.9 gives effective descent in the actual pairwise category. -/
instance comparisonIsEquivalence : (comparison E rank d cover).IsEquivalence := by
  letI : ((models E rank d).toDescentData cover.f).IsEquivalence :=
    fppfPolynomialComparison_isEquivalence E rank d cover
  exact CoeffPairs.comparisonIsEquivalence _ _

/-- The open-cover comparison keeps the original index universe. -/
theorem zariski_isEquivalence (opens : Scheme.OpenCover.{v} X) :
    (CoeffPairs.comparison (models E rank d) opens.f).IsEquivalence := by
  letI : ((models E rank d).toDescentData opens.f).IsEquivalence :=
    zariskiPolynomialComparison_isEquivalence E rank d opens
  exact CoeffPairs.comparisonIsEquivalence _ _

/-- Forward comparison on linear maps is the original sheaf pullback. -/
theorem comparison_app {A B : SheafPolynomialModel X (equationTheory E) rank d}
    (h : A ⟶ B) (i : cover.I₀) :
    ((CoeffPairs.extend (models E rank d) cover.f).map
      ((comparison E rank d cover).map h)).hom i = h.pullback (cover.f i) :=
  fppfPolynomialComparisonEquivalence_map E rank d cover h i

/-- Recover the whole linear map, including its preservation constraints. -/
def homEquiv (A B : SheafPolynomialModel X (equationTheory E) rank d) :
    (A ⟶ B) ≃ ((comparison E rank d cover).obj A ⟶ (comparison E rank d cover).obj B) :=
  (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (comparison E rank d cover)).homEquiv

/-- Recover every component of a compatible family of linear arrows. -/
theorem preimage_app {A B : SheafPolynomialModel X (equationTheory E) rank d}
    (h : (comparison E rank d cover).obj A ⟶ (comparison E rank d cover).obj B) (i : cover.I₀) :
    ((homEquiv E rank d cover A B).symm h).pullback (cover.f i) =
      ((CoeffPairs.extend (models E rank d) cover.f).map h).hom i :=
  (comparison_app E rank d cover _ i).symm.trans (congrArg
    (fun k => ((CoeffPairs.extend (models E rank d) cover.f).map k).hom i)
    ((homEquiv E rank d cover A B).apply_symm_apply h))

end SHIGURE.PolyCover
