import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalPointModels

/-! # Canonical frame calculations for the original pairwise GL cocycle

The original pairwise matrices are pulled along the actual diagonal and
triple-overlap maps. Canonical finite-free pullback comparisons turn those
matrix equations into equations of the original carrier isomorphisms.
All objects and frames remain independent variables in these calculations.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePairwiseFrames
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open RealizationFamilies

variable {X Y : Scheme.{u}} {sig : Signature.{u}}
  (rank : sig.SortType → ℕ)
  (E F : sig.SortType → X.Modules)
  (source : ∀ s, Marked.freeModuleSheaf X (rank s) ≅ E s)
  (target : ∀ s, Marked.freeModuleSheaf X (rank s) ≅ F s)

/-- Reconstructing the original GL after coefficient pullback is the actual
pullback of the same carrier isomorphism in the canonical pulled frames. -/
theorem framedGL_pullback (f : Y ⟶ X)
    (G : PolynomialBasisFamily Γ(X, ⊤) rank) (s : sig.SortType) :
    ((freeChartCarrierIsoBasisEquiv (X := Y) rank
      (fun s => (Scheme.Modules.pullback f).obj (E s))
      (fun s => (Scheme.Modules.pullback f).obj (F s))
      (canonicalPulledFrame rank E source f)
      (canonicalPulledFrame rank F target f)).symm
        (PolynomialBasisFamily.mapRing f.appTop.hom G) s).hom =
      (Scheme.Modules.pullback f).map
        (((freeChartCarrierIsoBasisEquiv rank E F source target).symm G s).hom) := by
  have automorphism := congrFun (polynomialBasisSheafAutomorphism_pullback f rank G) s
  change ((canonicalPulledFrame rank E source f s).symm ≪≫
    polynomialBasisSheafAutomorphismMulEquiv Y rank
      (PolynomialBasisFamily.mapRing f.appTop.hom G) s ≪≫
        canonicalPulledFrame rank F target f s).hom =
      (Scheme.Modules.pullback f).map
        (((source s).symm ≪≫ polynomialBasisSheafAutomorphismMulEquiv X rank G s ≪≫ target s).hom)
  rw [automorphism]
  simp only [canonicalPulledFrame, RealizationFamilies.Quotient.freeSheafAutomorphismPullback,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Successive canonical frames agree with the original composite frame
through the actual module pullback composition isomorphism. -/
theorem pulledFrame_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (s : sig.SortType) :
    canonicalPulledFrame rank
        (fun t => (Scheme.Modules.pullback f).obj (E t))
        (canonicalPulledFrame rank E source f) g s ≪≫
      (Scheme.Modules.pullbackComp g f).app (E s) =
        canonicalPulledFrame rank E source (g ≫ f) s := by
  apply Iso.ext
  have natural := (Scheme.Modules.pullbackComp g f).hom.naturality (source s).hom
  change (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (source s).hom) ≫
      (Scheme.Modules.pullbackComp g f).hom.app (E s) =
    (Scheme.Modules.pullbackComp g f).hom.app (Marked.freeModuleSheaf X (rank s)) ≫
      (Scheme.Modules.pullback (g ≫ f)).map (source s).hom at natural
  simp only [canonicalPulledFrame, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [natural]
  have free := freeModuleSheafPullbackIso_inv_comp f g (rank s)
  simpa only [Category.assoc] using
    congrArg (fun h => h ≫ (Scheme.Modules.pullback (g ≫ f)).map (source s).hom) free

end SHIGURE.ConstrainedChanges.PolynomialCandidatePairwiseFrames
