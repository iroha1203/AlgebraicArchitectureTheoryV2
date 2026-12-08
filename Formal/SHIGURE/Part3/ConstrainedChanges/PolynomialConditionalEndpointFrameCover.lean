import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSimultaneousAffineFrames
import Formal.SHIGURE.Part2.Schemes.Effective.ProductRefinement
import Formal.SHIGURE.Part1.TheorySortMaps

/-! # Actual affine frame covers of the independently prescribed endpoint -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

variable {X : Scheme.{u}} {S : Type u} [Finite S]
  (M : S → X.Modules) (n : S → ℕ)
  (rank : ∀ s, IsFiniteLocallyFreeOfRank (M s) (n s))

private def selectedFrameOpen (x : X) : X.affineOpens :=
  Classical.choose (exists_simultaneousAffineFrames M n rank x)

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

/-- The charts on an original cover member use the restrictions of the
prescribed endpoint carriers to that very member. -/
def endpointMemberFrameCover (cover : FppfCover.{u,v} X) (r : cover.I₀) :
    Scheme.OpenCover (cover.X r) :=
  affineFrameOpenCover
    (fun s => (Scheme.Modules.pullback (cover.f r)).obj (M s)) n
    (fun s => (rank s).pullback (f := cover.f r))

/-- Refine each original fppf member by actual simultaneous affine frames of
its restrictions of the prescribed carriers. -/
def endpointFppfFrameRefinement (cover : FppfCover.{u,v} X) : FppfCover.{u,max u v} X := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun U => inferInstanceAs (LocallyOfFinitePresentation (𝟙 U)) }
  exact cover.bind (fun r => effectiveOpenCoverAsFppf (endpointMemberFrameCover M n rank cover r))

/-- On the refined family the chosen frames are frames of the prescribed
actual carriers pulled back along the composite cover maps. -/
def endpointFppfFrameRefinement_frame (cover : FppfCover.{u,v} X)
    (r : (endpointFppfFrameRefinement M n rank cover).I₀) (s : S) :
    Marked.freeModuleSheaf ((endpointFppfFrameRefinement M n rank cover).X r) (n s) ≅
      (Scheme.Modules.pullback ((endpointFppfFrameRefinement M n rank cover).f r)).obj (M s) := by
  let U := endpointMemberFrameCover M n rank cover r.1
  let g := U.f r.2
  let f := cover.f r.1
  change Marked.freeModuleSheaf (U.X r.2) (n s) ≅ (Scheme.Modules.pullback (g ≫ f)).obj (M s)
  exact affineFrameOpenCover_frame (fun t => (Scheme.Modules.pullback f).obj (M t)) n
    (fun t => (rank t).pullback (f := f)) r.2 s ≪≫ (Scheme.Modules.pullbackComp g f).app (M s)

/-- The actual ambient theory isomorphism transports finiteness of all
the original sorts to the independently specified target theory. -/
theorem endpointTheory_sortFinite {A U : Theory.{u}} [Finite A.signature.SortType] (τ : A ≅ U) :
    Finite U.signature.SortType :=
  Finite.of_surjective (Theory.sortMap τ.hom) (fun t =>
    ⟨Theory.sortMap τ.inv t, by
      have h := congrFun (congrArg (fun f : U ⟶ U => Theory.sortMap f) τ.inv_hom_id) t
      simpa only [Theory.sortMap_comp, Function.comp_apply, Theory.sortMap_id, id_eq] using h⟩)

end SHIGURE.PolynomialRealizations
