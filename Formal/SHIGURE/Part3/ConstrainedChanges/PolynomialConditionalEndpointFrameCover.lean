import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSimultaneousAffineFrames

/-!
# Actual affine frame covers of the independently prescribed endpoint

## Implementation notes

Index the affine cover by points and choose one simultaneous frame near each point. An
enumeration of all possible frames would add unneeded choices to the index; only an open
cover carrying one frame per sort is required.
-/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

variable {X : Scheme.{u}} {S : Type u} [Finite S]
  (M : S → X.Modules) (n : S → ℕ)
  (rank : ∀ s, IsFiniteLocallyFreeOfRank (M s) (n s))

/-- Choose an affine neighborhood framing all finitely many locally free carriers of prescribed
ranks for the charts of Corollary 8.9. -/
private def selectedFrameOpen (x : X) : X.affineOpens :=
  Classical.choose (exists_simultaneousAffineFrames M n rank x)

/-- Each simultaneous frame neighborhood contains its indexing point, giving surjectivity of the
cover used for Corollary 8.9. -/
private theorem selectedFrameOpen_contains (x : X) :
    x ∈ (selectedFrameOpen M n rank x).1 :=
  (Classical.choose_spec (exists_simultaneousAffineFrames M n rank x)).1

/-- The original pointwise frames supply an actual affine open covering family. -/
def affineFrameOpenCover : X.OpenCover where
  I₀ := X
  X x := Spec (.of Γ(X, (selectedFrameOpen M n rank x).1))
  f x := (selectedFrameOpen M n rank x).property.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ⟨x, ?_⟩, ?_⟩
    · let U := selectedFrameOpen M n rank x
      have hx : x ∈ U.1 := selectedFrameOpen_contains M n rank x
      change x ∈ Set.range U.property.fromSpec
      exact ⟨U.property.primeIdealOf ⟨x, hx⟩, U.property.fromSpec_primeIdealOf ⟨x, hx⟩⟩
    · intro x
      change IsOpenImmersion (selectedFrameOpen M n rank x).property.fromSpec
      infer_instance

/-- The chosen affine open covering family carries all the original frames. -/
def affineFrameOpenCover_frame (x : (affineFrameOpenCover M n rank).I₀) (s : S) :
    Marked.freeModuleSheaf ((affineFrameOpenCover M n rank).X x) (n s) ≅
      (Scheme.Modules.pullback ((affineFrameOpenCover M n rank).f x)).obj (M s) :=
  (Classical.choice (Classical.choose_spec (exists_simultaneousAffineFrames M n rank x)).2) s

end SHIGURE.PolynomialRealizations
