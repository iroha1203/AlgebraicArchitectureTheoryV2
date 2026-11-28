import Formal.SHIGURE.Part2.Marked.MarkedRealizations
import Formal.SHIGURE.Part2.Schemes.AffineModuleEpimorphisms

/-! # Actual affine readings of marked scheme realizations

Definition 6.3 reads the original marking on any affine open as a
surjective map from its named finite free coefficient module. The
carriers and primitive operations are the actual section realization;
the kernel quotient and its arbitrary scalar extension therefore apply
to the same marking, without an externally supplied comparison.

## Implementation notes

The affine section ring is used directly, retaining the actual section
carriers and operations. This avoids choosing coefficient presentations
or replacing a given scheme marking by a separate surjective linear map.
-/

namespace SHIGURE.RealizationFamilies.Marked

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open scoped TensorProduct

noncomputable section
universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable {X : Scheme.{u}} {b : X ⟶ Spec (CommRingCat.of k)}

/-- Read the actual marking and primitive operations on an affine open.
Its linear surjectivity follows from the given sheaf epimorphism and
quasi-coherence, rather than being supplied as an additional input. -/
def schemeMarkedAffineSections (A : SchemeMarkedRealization P generators rank b)
    (U : X.affineOpens) : AffineMarkedRealization P generators rank (sectionBaseMap b U.1) := by
  let D : AffineMarkedData P generators rank (sectionBaseMap b U.1) :=
    { realization := ⟨sectionsStructure A.obj.realization.obj U.1,
        schemeRealizationProperty_affine A.obj.realization.property U⟩
      marking := fun s => ((A.obj.marking s).val.app (op U.1)).hom.comp
        (SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s)).symm.toLinearMap }
  refine ⟨D, fun s => ?_⟩
  letI : Epi (A.obj.marking s) := A.property s
  exact (SchemeDescent.affineSections_surjective_of_epi (A.obj.marking s)
    (SchemeDescent.freeModuleSheaf_quasiCoherent X (generators s))
    (A.obj.realization.property.1 s).1.quasiCoherent U).comp
      (SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s)).symm.surjective

/-- The coefficient marking uses the original section map after the
canonical inverse free-coordinate comparison. This is its linear-map API. -/
theorem schemeMarkedAffineSections_marking_eq
    (A : SchemeMarkedRealization P generators rank b) (U : X.affineOpens) (s : sig.SortType) :
    (schemeMarkedAffineSections P generators rank A U).val.marking s =
      ((A.obj.marking s).val.app (op U.1)).hom.comp
        (SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s)).symm.toLinearMap := rfl

/-- The affine marking is exactly evaluation of the original sheaf
marking on the original free section, in its named standard coordinates. -/
theorem schemeMarkedAffineSections_marking
    (A : SchemeMarkedRealization P generators rank b) (U : X.affineOpens)
    (s : sig.SortType)
    (x : (freeModuleSheaf X (generators s)).val.obj (op U.1)) :
    (schemeMarkedAffineSections P generators rank A U).val.marking s
      (SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s) x) =
        (A.obj.marking s).val.app (op U.1) x := by
  change (A.obj.marking s).val.app (op U.1)
    ((SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s)).symm
      (SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s) x)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The kernel in Definition 6.3 consists precisely of the named free
sections killed by the actual scheme marking. -/
theorem schemeMarkedAffineSections_mem_kernel_iff
    (A : SchemeMarkedRealization P generators rank b) (U : X.affineOpens)
    (s : sig.SortType)
    (x : (freeModuleSheaf X (generators s)).val.obj (op U.1)) :
    SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s) x ∈
      affineMarkingKernel P generators rank (schemeMarkedAffineSections P generators rank A U) s ↔
        (A.obj.marking s).val.app (op U.1) x = 0 := by
  change (schemeMarkedAffineSections P generators rank A U).val.marking s
    (SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s) x) = 0 ↔ _
  rw [schemeMarkedAffineSections_marking]

/-- The quotient by the actual marking kernel recovers the unchanged
carrier of sections on the affine open (Definition 6.3). -/
def schemeMarkedAffineSectionsQuotientIso
    (A : SchemeMarkedRealization P generators rank b) (U : X.affineOpens) (s : sig.SortType) :
    ((Fin (generators s) → Γ(X, U.1)) ⧸
      affineMarkingKernel P generators rank (schemeMarkedAffineSections P generators rank A U) s)
        ≃ₗ[Γ(X, U.1)] (A.obj.realization.obj.carrier s).val.obj (op U.1) :=
  affineMarkedQuotientIso P generators rank (schemeMarkedAffineSections P generators rank A U) s

/-- Quotient recovery preserves each original marking value, fixing its
comparison with the actual scheme carrier rather than an abstract quotient. -/
theorem schemeMarkedAffineSectionsQuotientIso_mk
    (A : SchemeMarkedRealization P generators rank b) (U : X.affineOpens) (s : sig.SortType)
    (x : (freeModuleSheaf X (generators s)).val.obj (op U.1)) :
    schemeMarkedAffineSectionsQuotientIso P generators rank A U s
      (Submodule.Quotient.mk
        (SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s) x)) =
          (A.obj.marking s).val.app (op U.1) x := by
  exact schemeMarkedAffineSections_marking P generators rank A U s x

/-- The kernel-and-operation quotient recovers all actual primitive
section operations and every original named marking value together. -/
theorem schemeMarkedAffineSections_kernel_comparison
    (A : SchemeMarkedRealization P generators rank b) (U : X.affineOpens) :
    ∃ e : (kernelDataOfMarked P generators rank
        (schemeMarkedAffineSections P generators rank A U)).toStructure ≅
          sectionsStructure A.obj.realization.obj U.1,
      ∀ (s : sig.SortType)
        (x : (freeModuleSheaf X (generators s)).val.obj (op U.1)),
        e.hom.onSort s (Submodule.Quotient.mk
          (SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s) x)) =
            (A.obj.marking s).val.app (op U.1) x := by
  obtain ⟨e, he⟩ := kernelDataOfMarked_comparison P generators rank
    (schemeMarkedAffineSections P generators rank A U)
  refine ⟨e, fun s x => ?_⟩
  exact (he s (SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s) x)).trans
    (schemeMarkedAffineSections_marking P generators rank A U s x)

/-- Split exactness of the actual marking identifies its extended kernel
under every coefficient change, including nonflat changes. -/
theorem schemeMarkedAffineSections_kernel_baseChange
    (A : SchemeMarkedRealization P generators rank b) (U : X.affineOpens) (s : sig.SortType)
    (S : Type u) [CommRing S] [Algebra Γ(X, U.1) S] :
    Function.Injective
      ((affineMarkingKernel P generators rank (schemeMarkedAffineSections P generators rank A U) s
        ).subtype.baseChange S) ∧
    LinearMap.range
      ((affineMarkingKernel P generators rank (schemeMarkedAffineSections P generators rank A U) s
        ).subtype.baseChange S) =
      LinearMap.ker (((schemeMarkedAffineSections P generators rank A U).val.marking s).baseChange S) :=
  affineMarking_kernel_baseChange P generators rank
    (schemeMarkedAffineSections P generators rank A U) s

section Coefficients

variable {R : Type u} [CommRing R] (c : k →+* R)

/-- Abstract section recovery keeps the affine equivalence's concrete
carrier construction out of section-functor type checking. -/
private def coefficientSectionsIso {T : CommRingCat.{u}} {M : ModuleCat.{u} T}
    {N : (Spec T).Modules} (e : tilde M ≅ N) :
    M ≅ (moduleSpecΓFunctor (R := T)).obj N :=
  (tilde.toTildeΓNatIso (R := T)).app M ≪≫
    (moduleSpecΓFunctor (R := T)).mapIso e

/-- Abstract section recovery evaluates the actual tilde section and
then the supplied sheaf isomorphism. -/
private theorem coefficientSectionsIso_hom_apply {T : CommRingCat.{u}} {M : ModuleCat.{u} T}
    {N : (Spec T).Modules} (e : tilde M ≅ N) (x : M) :
    (coefficientSectionsIso e).hom x =
      e.hom.val.app (op ⊤) (StructureSheaf.toOpenₗ T M ⊤ x) := rfl

/-- Read an actual realization on `Spec R` over the original coefficient
ring through the existing affine equivalence, retaining its full operations. -/
def schemeMarkedCoefficientRealization
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c))) :
    AffineRealization P rank c :=
  (affineSchemeRealizationEquivalence P rank c).inverse.obj A.obj.realization

/-- The affine equivalence's counit identifies the associated sheaves of
the recovered coefficient carriers with the original scheme carriers. -/
def schemeMarkedCoefficientCarrierIso
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) :
    tilde ((schemeMarkedCoefficientRealization P generators rank c A).obj.carrier s) ≅
      A.obj.realization.obj.carrier s :=
  schemeTensorCarrierIso
    ((schemeRealizationProperty P rank (Spec.map (CommRingCat.ofHom c))).ι.mapIso
      ((affineSchemeRealizationEquivalence P rank c).counitIso.app A.obj.realization)) s

/-- Full faithfulness reads the original sheaf marking as a coefficient
map on `R^m`, using the same canonical named free source and counit. -/
def schemeMarkingCoefficientMap
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) :
    ModuleCat.of R (Fin (generators s) → R) ⟶
      (schemeMarkedCoefficientRealization P generators rank c A).obj.carrier s :=
  (tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).preimage
    ((SchemeDescent.freeModuleSheafAffineIso (CommRingCat.of R) (generators s)).inv ≫
      A.obj.marking s ≫ (schemeMarkedCoefficientCarrierIso P generators rank c A s).inv)

/-- The recovered coefficient map is exactly the original marking under
the actual free-source comparison and the realization counit. -/
theorem schemeMarkingCoefficientMap_marking
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) :
    (SchemeDescent.freeModuleSheafAffineIso (CommRingCat.of R) (generators s)).hom ≫
        tilde.map (schemeMarkingCoefficientMap P generators rank c A s) ≫
          (schemeMarkedCoefficientCarrierIso P generators rank c A s).hom = A.obj.marking s := by
  change _ ≫ (tilde.functor (CommRingCat.of R)).map
    (schemeMarkingCoefficientMap P generators rank c A s) ≫ _ = _
  rw [schemeMarkingCoefficientMap, Functor.FullyFaithful.map_preimage]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual epimorphic scheme marking supplies a surjective linear
marking over the original ring `R`; no comparison or surjectivity certificate
is accepted as external input. -/
def schemeMarkedCoefficients
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c))) :
    AffineMarkedRealization P generators rank c := by
  refine ⟨{ realization := schemeMarkedCoefficientRealization P generators rank c A
            marking := fun s => (schemeMarkingCoefficientMap P generators rank c A s).hom },
    fun s => ?_⟩
  letI : Epi (A.obj.marking s) := A.property s
  let T := tilde.functor (CommRingCat.of R)
  letI : T.Faithful := (tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).faithful
  have image : T.map (schemeMarkingCoefficientMap P generators rank c A s) =
      (SchemeDescent.freeModuleSheafAffineIso (CommRingCat.of R) (generators s)).inv ≫
        A.obj.marking s ≫ (schemeMarkedCoefficientCarrierIso P generators rank c A s).inv :=
    (tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).map_preimage _
  have hImage : Epi (T.map (schemeMarkingCoefficientMap P generators rank c A s)) := by
    rw [image]
    infer_instance
  letI : Epi (schemeMarkingCoefficientMap P generators rank c A s) := T.epi_of_epi_map hImage
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

/-- The kernel of the recovered `R^m` marking has the split-exact
arbitrary coefficient-change comparison required in Definition 6.3. -/
theorem schemeMarkedCoefficients_kernel_baseChange
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) (S : Type u) [CommRing S] [Algebra R S] :
    Function.Injective
      ((affineMarkingKernel P generators rank (schemeMarkedCoefficients P generators rank c A) s
        ).subtype.baseChange S) ∧
    LinearMap.range
      ((affineMarkingKernel P generators rank (schemeMarkedCoefficients P generators rank c A) s
        ).subtype.baseChange S) =
      LinearMap.ker (((schemeMarkedCoefficients P generators rank c A).val.marking s).baseChange S) :=
  affineMarking_kernel_baseChange P generators rank
    (schemeMarkedCoefficients P generators rank c A) s

/-- The quotient realization over `R` recovers the original scheme's
primitive structure through the existing associated-sheaf functor and counit. -/
def schemeMarkedCoefficientsKernelStructureIso
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c))) :
    tildeStructure (kernelDataOfMarked P generators rank
      (schemeMarkedCoefficients P generators rank c A)).toStructure ≅ A.obj.realization.obj := by
  let e := Classical.choose (kernelDataOfMarked_comparison P generators rank
    (schemeMarkedCoefficients P generators rank c A))
  exact (tildeStructureFunctor (CommRingCat.of R) sig).mapIso e ≪≫
    ((schemeRealizationProperty P rank (Spec.map (CommRingCat.ofHom c))).ι.mapIso
      ((affineSchemeRealizationEquivalence P rank c).counitIso.app A.obj.realization))

/-- The quotient structure comparison sends the named quotient projection
to the original scheme marking, including its actual free sheaf source. -/
theorem schemeMarkedCoefficientsKernelStructureIso_marking
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) :
    (SchemeDescent.freeModuleSheafAffineIso (CommRingCat.of R) (generators s)).hom ≫
      tilde.map (ModuleCat.ofHom
        (affineMarkingKernel P generators rank (schemeMarkedCoefficients P generators rank c A) s).mkQ) ≫
      (schemeMarkedCoefficientsKernelStructureIso P generators rank c A).hom.onSort s =
        A.obj.marking s := by
  let D := schemeMarkedCoefficients P generators rank c A
  let e := Classical.choose (kernelDataOfMarked_comparison P generators rank D)
  have he : ModuleCat.ofHom (affineMarkingKernel P generators rank D s).mkQ ≫
      ModuleCat.ofHom (e.hom.onSort s) = schemeMarkingCoefficientMap P generators rank c A s := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Classical.choose_spec (kernelDataOfMarked_comparison P generators rank D) s x
  change _ ≫ (tilde.functor (CommRingCat.of R)).map
    (ModuleCat.ofHom (affineMarkingKernel P generators rank D s).mkQ) ≫
    ((tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom (e.hom.onSort s)) ≫
      (schemeMarkedCoefficientCarrierIso P generators rank c A s).hom) = _
  rw [← Category.assoc ((tilde.functor (CommRingCat.of R)).map _), ← Functor.map_comp, he]
  exact schemeMarkingCoefficientMap_marking P generators rank c A s

/-- The original-ring coefficient carrier is the actual global-section
carrier, with scalars restricted along the canonical `ΓSpecIso` map.
The comparison uses the unmarked counit, rather than a chosen basis. -/
def schemeMarkedCoefficientSectionsIso
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) :
    (schemeMarkedCoefficientRealization P generators rank c A).obj.carrier s ≅
      (moduleSpecΓFunctor (R := CommRingCat.of R)).obj (A.obj.realization.obj.carrier s) :=
  coefficientSectionsIso (schemeMarkedCoefficientCarrierIso P generators rank c A s)

/-- Coefficient evaluation of the recovered marking is the actual global
section of the original marking. The free-source comparison fixes which
original free section represents each named coefficient vector. -/
theorem schemeMarkedCoefficientSectionsIso_marking
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) (x : Fin (generators s) → R) :
    (schemeMarkedCoefficientSectionsIso P generators rank c A s).hom
      (schemeMarkingCoefficientMap P generators rank c A s x) =
      (A.obj.marking s).val.app (op ⊤)
        ((SchemeDescent.freeModuleSheafAffineIso (CommRingCat.of R) (generators s)).inv.val.app (op ⊤)
          (StructureSheaf.toOpenₗ (CommRingCat.of R)
            (ModuleCat.of R (Fin (generators s) → R)) ⊤ x)) := by
  have diagram := schemeMarkingCoefficientMap_marking P generators rank c A s
  have inverse : tilde.map (schemeMarkingCoefficientMap P generators rank c A s) ≫
      (schemeMarkedCoefficientCarrierIso P generators rank c A s).hom =
      (SchemeDescent.freeModuleSheafAffineIso (CommRingCat.of R) (generators s)).inv ≫
        A.obj.marking s := by
    apply (cancel_epi
      (SchemeDescent.freeModuleSheafAffineIso (CommRingCat.of R) (generators s)).hom).1
    rw [Iso.hom_inv_id_assoc]
    exact diagram
  have evaluated := congrArg (fun f => f.val.app (op ⊤)
    (StructureSheaf.toOpenₗ (CommRingCat.of R)
      (ModuleCat.of R (Fin (generators s) → R)) ⊤ x)) inverse
  change (schemeMarkedCoefficientCarrierIso P generators rank c A s).hom.val.app (op ⊤)
    ((tilde.map (schemeMarkingCoefficientMap P generators rank c A s)).val.app (op ⊤)
      (StructureSheaf.toOpenₗ (CommRingCat.of R)
        (ModuleCat.of R (Fin (generators s) → R)) ⊤ x)) = _ at evaluated
  rw [tilde_map_toOpen] at evaluated
  change (coefficientSectionsIso
    (schemeMarkedCoefficientCarrierIso P generators rank c A s)).hom _ = _
  exact (coefficientSectionsIso_hom_apply
    (schemeMarkedCoefficientCarrierIso P generators rank c A s)
    (schemeMarkingCoefficientMap P generators rank c A s x)).trans evaluated

end Coefficients

end
end SHIGURE.RealizationFamilies.Marked
