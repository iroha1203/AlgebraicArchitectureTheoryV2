import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalModuleMarksMatrixOverlap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointPairwise
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode

/-!
# The rectangular endpoint triangle on the original geometric overlap

## Implementation notes

Keep the actual source and fixed-target frames pulled back along the original two
projections. The matrix at each original sort can be rectangular, so the two ambient
transition matrices belong to their separate carriers. Choosing a common rank or a single
transition would identify data which the fixed endpoint condition allows to vary.
-/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeDescent RealizationFamilies SemanticChanges

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {fixedRank : U.signature.SortType → ℕ} {fixedBounds : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U fixedRank fixedBounds)
  (a : Interpretation (equationTheory E) U)
  (L : ∀ i, SheafPolynomialEndpointIso a (D.obj i) (F.pullback (cover.f i)))
  (source : ∀ i s, Marked.freeModuleSheaf (cover.X i) (rank s) ≅ (D.obj i).str.carrier s)
  (target : ∀ i s, Marked.freeModuleSheaf (cover.X i) (fixedRank s) ≅
    (F.pullback (cover.f i)).str.carrier s)

/-- The actual pulled frames of the original endpoint on both legs of each
geometric overlap, read in the source and fixed-target module descent data. -/
def PolynomialFixedEndpointMatrixAtSort (s : sig.SortType) : Prop :=
  PolynomialModuleMarksMatrixPairwise cover
    (polynomialCarrierDescentData (equationTheory E) rank d cover D s)
    ((fppfModuleComparison cover).obj
      ⟨F.str.carrier (a.onSort s), (F.carrierRank (a.onSort s)).1.quasiCoherent⟩)
    (fun i => ((L i).onSort s).hom)
    (fun i j => canonicalPulledFrame rank (D.obj i).str.carrier (source i)
      (pullback.fst (cover.f i) (cover.f j)) s)
    (fun i j => canonicalPulledFrame rank (D.obj j).str.carrier (source j)
      (pullback.snd (cover.f i) (cover.f j)) s)
    (fun i j => canonicalPulledFrame fixedRank (F.pullback (cover.f i)).str.carrier (target i)
      (pullback.fst (cover.f i) (cover.f j)) (a.onSort s))
    (fun i j => canonicalPulledFrame fixedRank (F.pullback (cover.f j)).str.carrier (target j)
      (pullback.snd (cover.f i) (cover.f j)) (a.onSort s))

/-- The original endpoint matrix equations in the same pulled frames at each sort. -/
def PolynomialFixedEndpointMatrixCompatible : Prop :=
  ∀ s, PolynomialFixedEndpointMatrixAtSort E rank d cover D F a L source target s

end SHIGURE.PolynomialRealizations
