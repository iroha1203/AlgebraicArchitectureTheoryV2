import Formal.SHIGURE.Part2.Schemes.AffineSubmodulePullback

/-! # Epimorphisms from the full affine-submodule pullback source

The original affine span equations make the constructed pullback map locally
surjective for every scheme morphism. The native source remains the full
pulled-back module, including for nonflat maps.

## Implementation notes

The affine range calculation supplies actual section preimages. A local
section-surjectivity criterion then proves the native epimorphism by sheaf
separation and cancellation; it uses no injectivity or flatness.
-/

namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
noncomputable section
universe u

/-- Local surjectivity on section modules detects a native module-sheaf
 epimorphism. This helper uses the original sheaf separation condition. -/
private theorem moduleMap_epi_of_locally_surjective {Y : Scheme.{u}}
    {M N : Y.Modules} (p : M ⟶ N)
    (localSurj : ∀ (W : Y.Opens) (y : W), ∃ (V : Y.Opens) (_inside : V ≤ W),
      y.1 ∈ V ∧ Function.Surjective (p.val.app (op V)).hom) : Epi p := by
  constructor
  intro K a b hab
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  apply K.isSheaf.section_ext
  intro y hy
  obtain ⟨V, inside, hyV, surj⟩ := localSurj W ⟨y, hy⟩
  refine ⟨V, inside, hyV, ?_⟩
  obtain ⟨z, hz⟩ := surj (N.presheaf.map (homOfLE inside).op x)
  have na := congrArg (fun q => q x) (a.mapPresheaf.naturality (homOfLE inside).op)
  have nb := congrArg (fun q => q x) (b.mapPresheaf.naturality (homOfLE inside).op)
  have equal := congrArg (fun q : M ⟶ K => q.app V z) hab
  calc
    K.presheaf.map (homOfLE inside).op (a.app W x) =
        a.app V (N.presheaf.map (homOfLE inside).op x) := na.symm
    _ = a.app V (p.val.app (op V) z) := congrArg (a.app V) hz.symm
    _ = b.app V (p.val.app (op V) z) := equal
    _ = b.app V (N.presheaf.map (homOfLE inside).op x) := congrArg (b.app V) hz
    _ = K.presheaf.map (homOfLE inside).op (b.app W x) := nb

namespace AffineSubmoduleData
variable {X Y : Scheme.{u}} (f : Y ⟶ X) {CX : X.Modules} {CY : Y.Modules}
    (DX : AffineSubmoduleData CX) (DY : AffineSubmoduleData CY)
    (qcX : IsQuasiCoherentModule CX) (qcY : IsQuasiCoherentModule CY)
    (τ : (pullback f).obj CX ≅ CY)
    (baseChange : ∀ (U : X.affineOpens) (V : Y.affineOpens)
      (inside : V.1 ≤ f ⁻¹ᵁ U.1),
      DY.submodule V = Submodule.span Γ(Y, V.1)
        ((fun x : CX.val.obj (op U.1) =>
          τ.hom.val.app (op V.1) (affinePullbackSectionsMap f CX U V inside x)) ''
          (DX.submodule U : Set _)))

/-- The genuine affine span equation makes the original full-source comparison
surjective on every related affine section module, without flatness. -/
theorem pullbackMap_affine_surjective (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    Function.Surjective ((DX.pullbackMap f DY qcX qcY τ baseChange).val.app (op V.1)).hom := by
  intro y
  have hy : y.1 ∈ DY.submodule V := (DY.sections_affine V) ▸ y.2
  have hrange : y.1 ∈ ((DX.pullbackAmbientMap f qcX τ).val.app (op V.1)).hom.range := by
    rw [DX.pullbackAmbientMap_range f qcX τ U V inside, ← baseChange U V inside]
    exact hy
  obtain ⟨x, hx⟩ := hrange
  exact ⟨x, Subtype.ext hx⟩

/-- For every scheme morphism, the constructed map from the full pulled-back
source is a native epimorphism. Affine neighborhoods and the original span
law supply all local preimages; no image isomorphism is an input. -/
theorem pullbackMap_epi : Epi (DX.pullbackMap f DY qcX qcY τ baseChange) := by
  apply moduleMap_epi_of_locally_surjective
  intro W y
  have hy : f y.1 ∈ ⨆ U : X.affineOpens, U.1 := by
    rw [iSup_affineOpens_eq_top]
    trivial
  obtain ⟨U, hyU⟩ := Opens.mem_iSup.mp hy
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, inside⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show y.1 ∈ W ⊓ f ⁻¹ᵁ U.1 from ⟨y.2, hyU⟩) (W ⊓ f ⁻¹ᵁ U.1).isOpen
  refine ⟨V, inside.trans inf_le_left, hyV, ?_⟩
  exact DX.pullbackMap_affine_surjective f DY qcX qcY τ baseChange U ⟨V, hV⟩
    (inside.trans inf_le_right)

end AffineSubmoduleData
end
end SHIGURE.SchemeDescent
