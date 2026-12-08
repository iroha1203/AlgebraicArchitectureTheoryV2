import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalAffineCoverCarrierFrame

/-!
# A finite family of actual carriers has simultaneous affine frames

## Implementation notes

Take a common affine neighbourhood within the intersection of the finitely many trivializing
opens at a point. Separate neighbourhoods for each sort need not give one chart on which the
whole collection of primitive structure maps can be expressed.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

variable {X : Scheme.{u}} {S : Type u} [Finite S]
  (M : S → X.Modules) (n : S → ℕ)
  (rank : ∀ s, IsFiniteLocallyFreeOfRank (M s) (n s))

include rank in
/-- Choose a single affine chart inside the finitely many actual trivializing
neighborhoods and carry their frames through the original restrictions. -/
theorem exists_simultaneousAffineFrames (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty (∀ s, Marked.freeModuleSheaf (Spec (.of Γ(X, U.1))) (n s) ≅
        (Scheme.Modules.pullback U.property.fromSpec).obj (M s)) := by
  classical
  choose U contains frames using fun s => exists_affineCoverCarrierFrame (M s) (n s) (rank s) x
  have openIntersection : IsOpen (⋂ s : S, ((U s).1 : Set X)) :=
    isOpen_iInter_of_finite (fun s => (U s).1.isOpen)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, inside⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_iInter.mpr contains) openIntersection
  refine ⟨⟨V, hV⟩, hxV, ⟨fun s => ?_⟩⟩
  have sub : V ≤ (U s).1 := fun _ hy => (Set.mem_iInter.mp (inside hy)) s
  let g := Spec.map (X.presheaf.map (homOfLE sub).op)
  have fac : g ≫ (U s).property.fromSpec = hV.fromSpec :=
    (U s).property.map_fromSpec hV (homOfLE sub).op
  let readout := Classical.choice (frames s)
  exact (SchemeDescent.freeModuleSheafPullbackIso g (n s)).symm ≪≫
    (Scheme.Modules.pullback g).mapIso readout ≪≫
    (Scheme.Modules.pullbackComp g (U s).property.fromSpec).app (M s) ≪≫
    eqToIso (congrArg (fun f => (Scheme.Modules.pullback f).obj (M s)) fac)

end SHIGURE.PolynomialRealizations
