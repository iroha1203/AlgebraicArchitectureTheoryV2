import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverInverses
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsExample

/-! # Local detection of a collapsed domain in Setting 10.1 -/

noncomputable section
namespace SHIGURE.DomainCover.Example
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
open TensorDomains.Example TensorMono.Example
universe v
variable (U : FppfCover.{0,v} (Spec (CommRingCat.of ℤ)))

/-- The same designated relation with an identity or zero partial
domain map is distinguished on every fppf covering. -/
theorem local_contrast :
    (∀ i, valid sig (U.X i) (schemeStructurePullback (U.f i) (candidate (𝟙 line)))) ∧
    ¬ ∀ i, valid sig (U.X i) (schemeStructurePullback (U.f i) (candidate 0)) :=
  ⟨(valid_iff_cover U _).mp TensorDomains.Example.contrast.1,
    fun h => TensorDomains.Example.contrast.2 ((valid_iff_cover U _).mpr h)⟩

/-- The same noninvertible map of partial structures is an input for the
flat restriction on every piece of the cover. -/
theorem collapse_local (i : U.I₀) :
    letI : Flat (U.f i) := (U.map_prop i).1
    ((pull sig (U.f i)).map (extend collapse)).hom.hom.onSort (Sum.inl ()) = 0 := by
  letI : Flat (U.f i) := (U.map_prop i).1
  rw [pull_map]
  exact (Scheme.Modules.pullback (U.f i)).map_zero line line

/-- The original identity and zero domain maps are distinguished
inside the actual category of pairwise descent data. -/
theorem comparison_contrast :
    localValid sig U ((CoeffPairs.comparison (TensorCover.models (expanded sig)) U.f).obj
      (candidate (𝟙 line))) ∧
    ¬ localValid sig U ((CoeffPairs.comparison (TensorCover.models (expanded sig)) U.f).obj
      (candidate 0)) :=
  local_contrast U

/-- The example of a collapse of the output sort survives gluing along
every fppf cover as a genuinely noninvertible map of partial structures. -/
theorem recovered_collapse :
    ¬ IsIso (globalMap U ((comparison sig U).map (extend collapse))) := by
  intro h
  letI := isEquivalence sig U
  haveI : IsIso ((comparison sig U).map (extend collapse)) :=
    (isIso_iff U _).mpr ((globalMap_isIso_iff U _).mp h)
  exact collapse_not_iso (isIso_of_reflects_iso _ (comparison sig U))

end SHIGURE.DomainCover.Example
