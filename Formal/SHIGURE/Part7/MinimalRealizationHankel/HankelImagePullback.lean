import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelTableRank

/-!
# Arbitrary pullback of the Hankel kernels and images

The minor test alone suffices to commute both the kernel and the image
of each unshifted map with arbitrary change of coefficients. This
is the local splitting assertion in Theorem 23.10, before testing
the shifts or the written Laws.

## Implementation notes

Restriction of sheaves to an open immersion preserves monomorphisms.
On a pivot chart, both the image inclusion and the kernel inclusion
have retractions. Transporting those retractions around each affine
pullback square proves that the two pulled-back arrows remain monic.
Right exactness then identifies the pulled-back kernel.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent

noncomputable section

universe u

namespace HankelChart

section Abelian

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {A B : C} (f : A ⟶ B) (F : C ⥤ D)
variable [F.PreservesZeroMorphisms] [PreservesColimit (parallelPair (kernel.ι f) 0) F]
variable [Mono (F.map (kernel.ι f))]

/-- The original kernel also kills the canonical quotient onto the image. -/
private theorem kernel_projection_zero : kernel.ι f ≫ factorThruImage f = 0 := by
  rw [← cancel_mono (image.ι f), Category.assoc, image.fac, kernel.condition, zero_comp]

/-- Preserving the cokernel of the original kernel inclusion suffices
to identify its transport with the kernel of the transported quotient,
provided the inclusion stays monic. -/
private def mapped_kernel_quotient :
    IsLimit (KernelFork.ofι (F.map (kernel.ι f))
      (show F.map (kernel.ι f) ≫ F.map (factorThruImage f) = 0 from by
        rw [← F.map_comp, kernel_projection_zero, F.map_zero])) := by
  let h := isKernelOfComp (f := factorThruImage f) (image.ι f) f
    (kernelIsKernel f) (kernel_projection_zero f) (image.fac f)
  let hc : IsColimit (CokernelCofork.ofπ (factorThruImage f) (kernel_projection_zero f)) :=
    Abelian.epiIsCokernelOfKernel _ h
  exact Abelian.monoIsKernelOfCokernel _
    (CokernelCofork.mapIsColimit (f := kernel.ι f) _ hc F)

/-- A section of the quotient yields a retraction of the kernel inclusion
on the same chart. -/
private theorem mapped_kernel_retraction (s : F.obj (image f) ⟶ F.obj A)
    (hs : s ≫ F.map (factorThruImage f) = 𝟙 _) :
    ∃ t, F.map (kernel.ι f) ≫ t = 𝟙 _ := by
  let q := F.map (factorThruImage f)
  have he : (𝟙 _ - q ≫ s) ≫ q = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hs, Category.comp_id, Category.id_comp, sub_self]
  obtain ⟨t, ht⟩ := KernelFork.IsLimit.lift' (mapped_kernel_quotient f F) _ he
  change t ≫ F.map (kernel.ι f) = 𝟙 _ - q ≫ s at ht
  refine ⟨t, ?_⟩
  have hz : F.map (kernel.ι f) ≫ q = 0 := by
    rw [show q = F.map (factorThruImage f) from rfl, ← F.map_comp,
      kernel_projection_zero, F.map_zero]
  apply (cancel_mono (F.map (kernel.ι f))).mp
  rw [Category.assoc, ht, Preadditive.comp_sub, ← Category.assoc, hz,
    zero_comp, sub_zero, Category.id_comp, Category.comp_id]

/-- If both inclusions survive as monomorphisms, right exactness recovers
the kernel of the original arrow, not just that of its quotient. -/
private theorem preserves_kernel_of_mapped_monos [Mono (F.map (image.ι f))] :
    PreservesLimit (parallelPair f 0) F := by
  apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
  refine (isLimitMapConeForkEquiv' F (kernel.condition f)).symm ?_
  exact isKernelCompMono (mapped_kernel_quotient f F) (F.map (image.ι f))
    (by rw [← F.map_comp, image.fac])

end Abelian

variable {X Y : Scheme.{u}} {M N : X.Modules} {m n r : ℕ}

/-- A retraction on an affine neighbourhood of each point remains enough
after an arbitrary pullback, since a smaller affine neighbourhood maps
into each of the old ones. -/
theorem mono_pullback_of_affine_retractions (g : Y ⟶ X) (z : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ t, (Scheme.Modules.restrictFunctor U.property.fromSpec).map z ≫ t = 𝟙 _) :
    Mono ((Scheme.Modules.pullback g).map z) := by
  constructor
  intro P a b hab
  apply moduleHom_eq_of_open_pullbacks
  intro y
  obtain ⟨U, hy, t, ht⟩ := h (g y)
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, inside⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy (g ⁻¹ᵁ U.1).isOpen
  refine ⟨_, hV.fromSpec, hV.primeIdealOf ⟨y, hyV⟩, inferInstance,
    hV.fromSpec_primeIdealOf ⟨y, hyV⟩, ?_⟩
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let H := Scheme.Modules.pullback (Spec.map (g.appLE U.1 V inside))
  let L := Scheme.Modules.pullback g
  let R := Scheme.Modules.restrictFunctor hV.fromSpec
  let e : F ⋙ H ≅ L ⋙ R :=
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec) H ≪≫
      Scheme.Modules.pullbackComp (Spec.map (g.appLE U.1 V inside)) U.property.fromSpec ≪≫
      Scheme.Modules.pullbackCongr (IsAffineOpen.SpecMap_appLE_fromSpec g U.property hV inside) ≪≫
      (Scheme.Modules.pullbackComp hV.fromSpec g).symm ≪≫
      Functor.isoWhiskerLeft L (Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).symm
  have hf : (F ⋙ H).map z ≫ H.map t = 𝟙 _ := by
    rw [Functor.comp_map, ← H.map_comp, ht, H.map_id]
    rfl
  letI : Mono ((F ⋙ H).map z) := mono_of_mono_fac hf
  letI : Mono ((L ⋙ R).map z) := mono_of_mono_fac (e.inv.naturality z)
  apply map_eq_of_natIso (Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec)
  apply (cancel_mono ((L ⋙ R).map z)).mp
  rw [Functor.comp_map, ← R.map_comp, ← R.map_comp, hab]

variable (α : M ≅ freeModule X m) (β : N ≅ freeModule X n) (f : M ⟶ N)

/-- The actual image inclusion of a map satisfying the two minor ideals
remains a monomorphism under every change of the test scheme. -/
theorem mono_image_pullback (hm : MinorCondition α β f r) (g : Y ⟶ X) :
    Mono ((Scheme.Modules.pullback g).map (image.ι f)) := by
  apply mono_pullback_of_affine_retractions
  intro x
  obtain ⟨U, hx, p, hp⟩ := (minorCondition_iff_pivots α β f).mp hm x
  exact ⟨U, hx, (affine_split_of_pivot α β f U hp).2.2⟩

/-- The original kernel inclusion also remains monic. A section of the
quotient on the chosen pivot open retracts its kernel there. -/
theorem mono_kernel_pullback (hm : MinorCondition α β f r) (g : Y ⟶ X) :
    Mono ((Scheme.Modules.pullback g).map (kernel.ι f)) := by
  apply mono_pullback_of_affine_retractions
  intro x
  obtain ⟨U, hx, p, hp⟩ := (minorCondition_iff_pivots α β f).mp hm x
  obtain ⟨s, hs⟩ := (affine_split_of_pivot α β f U hp).2.1
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  letI : Mono (F.map (kernel.ι f)) := mono_restrict_open _ _
  exact ⟨U, hx, mapped_kernel_retraction f F s hs⟩

/-- The comparison is precisely the canonical kernel comparison, so it
identifies the actual two kernel arrows. -/
theorem kernelComparison_isIso (hm : MinorCondition α β f r) (g : Y ⟶ X) :
    IsIso (kernelComparison f (Scheme.Modules.pullback g)) := by
  letI := mono_image_pullback α β f hm g
  letI := mono_kernel_pullback α β f hm g
  letI := preserves_kernel_of_mapped_monos f (Scheme.Modules.pullback g)
  infer_instance

/-- Identify the two actual image factorizations after a coefficient
change. The isomorphism agrees with both quotient and inclusion. -/
theorem image_pullback (hm : MinorCondition α β f r) (g : Y ⟶ X) :
    let F := Scheme.Modules.pullback g
    ∃ e : F.obj (image f) ≅ image (F.map f),
      F.map (factorThruImage f) ≫ e.hom = factorThruImage (F.map f) ∧
        e.hom ≫ image.ι (F.map f) = F.map (image.ι f) := by
  let F := Scheme.Modules.pullback g
  letI := mono_image_pullback α β f hm g
  apply compare_image_factors
  rw [← F.map_comp, image.fac, image.fac]

end HankelChart

namespace HankelTable

variable {X Y : Scheme.{u}} {S : Type u} {Op : S → S → Type u}
variable [Fintype S] [∀ s t, Finite (Op s t)] {p q n : S → ℕ} {d : ℕ}

/-- Theorem 23.10, base change before operations or Laws are given. For
each sort the actual kernel comparison is invertible, and the pulled-back
state sheaf is the image of the pulled-back unshifted map. -/
theorem kernels_images_pullback (a : HankelTable X Op p q d) (hm : a.Minors n)
    (g : Y ⟶ X) (s : S) :
    let F := Scheme.Modules.pullback g
    IsIso (kernelComparison (a.hankelMap s) F) ∧
      ∃ e : F.obj (a.state s) ≅ image (F.map (a.hankelMap s)),
        F.map (a.projection s) ≫ e.hom = factorThruImage (F.map (a.hankelMap s)) ∧
          e.hom ≫ image.ι (F.map (a.hankelMap s)) = F.map (a.inclusion s) :=
  ⟨HankelChart.kernelComparison_isIso _ _ _ (hm s) g,
    HankelChart.image_pullback _ _ _ (hm s) g⟩

end HankelTable

end

end SHIGURE.MinimalScheme
