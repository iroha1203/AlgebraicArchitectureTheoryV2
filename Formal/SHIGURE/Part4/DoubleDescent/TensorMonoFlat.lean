import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoSections

/-! # Preservation of quasi-coherent inclusions by flat pullback -/

noncomputable section
namespace SHIGURE.TensorMono
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace SchemeDescent
universe u
variable {X Y : Scheme.{u}} {M N : X.Modules}

/-- The affine opens upstairs lying over a single affine open downstairs
form a basis, without imposing affineness on the morphism. -/
private theorem adapted_basis (f : Y ⟶ X) :
    Opens.IsBasis (Set.range (fun V : {V : Y.affineOpens // ∃ U : X.affineOpens,
        V.1 ≤ f ⁻¹ᵁ U.1} => V.val.1)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W y hy
  have h : f y ∈ ⨆ U : X.affineOpens, U.1 := by
    rw [iSup_affineOpens_eq_top]
    trivial
  obtain ⟨U, hyU⟩ := Opens.mem_iSup.mp h
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hv⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show y ∈ W ⊓ f ⁻¹ᵁ U.1 from ⟨hy, hyU⟩) (W ⊓ f ⁻¹ᵁ U.1).isOpen
  exact ⟨V, ⟨⟨⟨V, hV⟩, U, hv.trans inf_le_right⟩, rfl⟩, hyV, hv.trans inf_le_left⟩

/-- Flat pullback of a quasi-coherent submodule is still an inclusion
of actual module sheaves, as required for relations and domains. -/
theorem flat_mono (f : Y ⟶ X) [Flat f] (hM : IsQuasiCoherentModule M)
    (hN : IsQuasiCoherentModule N) (j : M ⟶ N) [Mono j] :
    Mono ((Scheme.Modules.pullback f).map j) := by
  constructor
  intro P a b h
  apply (Scheme.Modules.toPresheaf Y).map_injective
  let A := (Scheme.Modules.pullback f).obj M
  apply TopCat.Sheaf.hom_ext P.presheaf ⟨A.presheaf, A.isSheaf⟩ (adapted_basis f)
  rintro ⟨V, U, inside⟩
  ext x
  apply flat_sections f hM hN j U V inside
  exact congrArg (fun m => m.val.app (op V.1) x) h

end SHIGURE.TensorMono
