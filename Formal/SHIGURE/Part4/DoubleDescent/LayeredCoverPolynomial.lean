import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverTransport
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverArithmetic

/-! # Polynomial conditions on the coefficient axis of Theorem 10.6

## Implementation notes

Keep the ranks, degree bounds and actual equations in the underlying
pseudofunctor. Only the arithmetic tests use the given scalar map to
the base. The change of presentation retains every linear state map.
-/

noncomputable section
namespace SHIGURE.PolyCover
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open CoeffPairs.Nerve
universe u v
variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (U : FppfCover.{u,v} X)
  {R : Type u} [CommRing R] {J : Type u} (c : R →+* Γ(X, ⊤))
  (L : J → ArithmeticEquation R sig)

/-- Arithmetic conditions on the actual coefficient transitions. -/
abbrev nerve := checked (localLaws E rank d U c L)

/-- Every scalar test is invariant under a chart isomorphism. -/
theorem localLaws_of_iso {D B : Data E rank d U} (e : D ≅ B)
    (h : localLaws E rank d U c L D) : localLaws E rank d U c L B := by
  intro i j
  let p := descentEvaluation (models E rank d) U.f i
  let g := p.mapIso ((CoeffPairs.extend _ _).mapIso e)
  exact (SheafPolynomialModel.satisfiesLaw_iff_iso g
    ((U.f i).appTop.hom.comp c) (L j).2.2).mp (h i j)

/-- A change of transition presentation retains both kinds of tests. -/
theorem nerve_of_iso {D B : Raw (models E rank d) U.f} (e : D ≅ B) :
    nerve E rank d U c L D → nerve E rank d U c L B :=
  checked_of_iso _ (localLaws_of_iso E rank d U c L) e

/-- The comparison on bounded polynomial realizations with arithmetic Laws. -/
def nerveComparison :
    (arithmeticModelProperty E rank d c L).FullSubcategory ⥤
      (nerve E rank d U c L).FullSubcategory :=
  arithmetic E rank d U c L ⋙ includePairs _

/-- Local linear maps are the original pullbacks in Proposition 7.9. -/
theorem nerveComparison_map {A B : (arithmeticModelProperty E rank d c L).FullSubcategory}
    (g : A ⟶ B) (i : U.I₀) :
    ((nerveComparison E rank d U c L).map g).hom.app i = g.hom.pullback (U.f i) :=
  comparison_app E rank d U g.hom i

/-- The comparison remains an equivalence for the original fppf family. -/
theorem nerveEquiv : (nerveComparison E rank d U c L).IsEquivalence := by
  letI := includePairs_equiv (localLaws E rank d U c L)
  change (arithmetic E rank d U c L ⋙ includePairs _).IsEquivalence
  infer_instance

/-- The same result on the given open family without reindexing. -/
theorem nerveZariski (V : Scheme.OpenCover.{v} X) :
    (nerveComparison E rank d (effectiveOpenCoverAsFppf V) c L).IsEquivalence :=
  nerveEquiv E rank d _ c L

end SHIGURE.PolyCover
