import Formal.SHIGURE.Part2.Schemes.FppfLocalModuleIsomorphisms
import Formal.SHIGURE.Part2.Schemes.FppfEpimorphisms
import Formal.SHIGURE.Part2.Schemes.AffineModuleSections
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Exactness of a quasi-coherent quotient detected fppf locally

The canonical map from the native module cokernel is invertible when its
canonical pullback comparisons are invertible on an original fppf cover.
Affine sections retain this cokernel and therefore identify its kernel
with the original source range. No kernel quasi-coherence is assumed.
-/

noncomputable section
namespace SHIGURE.SchemeDescent.FppfModuleCokernelExactness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open CategoryTheory.Pseudofunctor
universe u

/-- The canonical cokernel comparison transports the original descended map through an ordinary functor. -/
private theorem cokernelComparison_desc {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasCokernels C] [HasCokernels D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] {E M N : C}
    (i : E ⟶ M) (p : M ⟶ N) (hi : i ≫ p = 0) :
    cokernelComparison i F ≫ F.map (cokernel.desc i p hi) =
      cokernel.desc (F.map i) (F.map p) (by rw [← F.map_comp, hi, F.map_zero]) := by
  apply (cancel_epi (cokernel.π (F.map i))).1
  rw [π_comp_cokernelComparison_assoc, ← F.map_comp, cokernel.π_desc, cokernel.π_desc]

/-- A colimit cokernel cofork makes its original canonical descended map an isomorphism. -/
private theorem cokernelDesc_isIso_of_isColimit {C : Type*} [Category C]
    [HasZeroMorphisms C] [HasCokernels C] {E M N : C}
    (i : E ⟶ M) (p : M ⟶ N) (hi : i ≫ p = 0)
    (hc : IsColimit (CokernelCofork.ofπ p hi)) : IsIso (cokernel.desc i p hi) := by
  let e := (cokernelIsCokernel i).coconePointUniqueUpToIso hc
  have hπ : cokernel.π i ≫ e.hom = p :=
    (cokernelIsCokernel i).comp_coconePointUniqueUpToIso_hom hc WalkingParallelPair.one
  have he : e.hom = cokernel.desc i p hi := by
    apply (cancel_epi (cokernel.π i)).1
    rw [hπ, cokernel.π_desc]
  rw [← he]
  infer_instance

/-- The actual quasi-coherent fiber used in the local comparison. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- A native isomorphism between quasi-coherent objects is an isomorphism in their full fiber. -/
private theorem quasiCoherent_isIso_of_underlying {X : Scheme.{u}}
    {M N : Q.obj (.mk (op X))} (f : M ⟶ N) (h : IsIso f.hom) : IsIso f := by
  haveI : IsIso (((quasiCoherentModulesProperty.prop (.mk (op X))).ι).map f) := h
  exact ((quasiCoherentModulesProperty.prop (.mk (op X))).fullyFaithfulι).isIso_of_isIso_map f

/-- Native isomorphisms of quasi-coherent modules are detected on the actual original fppf cover. -/
private theorem native_isIso_of_fppfPullbacks {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (qcM : IsQuasiCoherentModule M) (qcN : IsQuasiCoherentModule N)
    (cover : FppfCover.{u,u} X) (localIso : ∀ a, IsIso ((Scheme.Modules.pullback (cover.f a)).map f)) :
    IsIso f := by
  let M' : Q.obj (.mk (op X)) := ⟨M,qcM⟩
  let N' : Q.obj (.mk (op X)) := ⟨N,qcN⟩
  let f' : M' ⟶ N' := ObjectProperty.homMk f
  haveI (a : cover.I₀) : IsIso ((Q.map (cover.f a).op.toLoc).toFunctor.map f') :=
    quasiCoherent_isIso_of_underlying _ (localIso a)
  let e := fun a => asIso ((Q.map (cover.f a).op.toLoc).toFunctor.map f')
  have incl (a : cover.I₀) : (e a).hom ≫
      (Q.map (cover.f a).op.toLoc).toFunctor.map (𝟙 N') =
        (Q.map (cover.f a).op.toLoc).toFunctor.map f' := by simp [e]
  have pairMono (a b : cover.I₀) : Mono
      ((Q.map (pullback.snd (cover.f a) (cover.f b) ≫ cover.f b).op.toLoc).toFunctor.map (𝟙 N')) := by
    infer_instance
  have hf : (fppfLocalModuleIso cover M' N' N' f' (𝟙 N') e incl pairMono).hom = f' := by
    simpa only [Category.comp_id] using
      fppfLocalModuleIso_hom_inclusion cover M' N' N' f' (𝟙 N') e incl pairMono
  haveI : IsIso f' := by rw [← hf]; infer_instance
  exact inferInstanceAs (IsIso (((quasiCoherentModulesProperty.prop (.mk (op X))).ι).map f'))

/-- Canonical fppf-local cokernel identifications imply the native global cokernel identification. -/
theorem cokernelDesc_isIso_of_fppfPullbacks {X : Scheme.{u}} {E M N : X.Modules}
    (i : E ⟶ M) (p : M ⟶ N) (hi : i ≫ p = 0)
    (qcE : IsQuasiCoherentModule E) (qcM : IsQuasiCoherentModule M)
    (qcN : IsQuasiCoherentModule N) (cover : FppfCover.{u,u} X)
    (localIso : ∀ a, IsIso (cokernel.desc ((Scheme.Modules.pullback (cover.f a)).map i)
      ((Scheme.Modules.pullback (cover.f a)).map p)
      (by rw [← (Scheme.Modules.pullback (cover.f a)).map_comp, hi, (Scheme.Modules.pullback (cover.f a)).map_zero]))) :
    IsIso (cokernel.desc i p hi) := by
  apply native_isIso_of_fppfPullbacks (cokernel.desc i p hi)
    (IsQuasiCoherentModule.cokernel i qcE qcM) qcN cover
  intro a
  letI := localIso a
  exact IsIso.of_isIso_fac_left (cokernelComparison_desc (Scheme.Modules.pullback (cover.f a)) i p hi)

/-- Global sections of a spectrum preserve zero module maps. -/
private theorem moduleSpecΓ_preservesZero (R : CommRingCat.{u}) :
    (moduleSpecΓFunctor (R := R)).PreservesZeroMorphisms where
  map_zero := by intro M N; rfl

/-- The tilde counits identify the canonical spectrum-section cokernel comparison itself. -/
private theorem spectrum_cokernelComparison_isIso {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (f : M ⟶ N)
    (qcM : IsQuasiCoherentModule M) (qcN : IsQuasiCoherentModule N) :
    letI := moduleSpecΓ_preservesZero R
    IsIso (cokernelComparison f (moduleSpecΓFunctor (R := R))) := by
  letI := moduleSpecΓ_preservesZero R
  let G := moduleSpecΓFunctor (R := R)
  letI : G.PreservesZeroMorphisms := moduleSpecΓ_preservesZero R
  let T := tilde.functor R
  haveI : IsIso M.fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr ((affineQuasiCoherent_iff_essImage R M).mp qcM)
  haveI : IsIso N.fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr ((affineQuasiCoherent_iff_essImage R N).mp qcN)
  have qcC : IsQuasiCoherentModule (cokernel f) := IsQuasiCoherentModule.cokernel f qcM qcN
  haveI : IsIso (cokernel f).fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr ((affineQuasiCoherent_iff_essImage R _).mp qcC)
  have naturality : T.map (G.map f) ≫ N.fromTildeΓ = M.fromTildeΓ ≫ f :=
    Scheme.Modules.fromTildeΓNatTrans.naturality f
  let e : T.obj (cokernel (G.map f)) ≅ cokernel f :=
    PreservesCokernel.iso T (G.map f) ≪≫
      cokernel.mapIso (T.map (G.map f)) f (asIso M.fromTildeΓ) (asIso N.fromTildeΓ) naturality
  have comm : T.map (cokernelComparison f G) ≫ (cokernel f).fromTildeΓ = e.hom := by
    apply (cancel_epi (T.map (cokernel.π (G.map f)))).1
    rw [← T.map_comp_assoc, π_comp_cokernelComparison]
    change T.map (G.map (cokernel.π f)) ≫ (cokernel f).fromTildeΓ = _
    have np : T.map (G.map (cokernel.π f)) ≫ (cokernel f).fromTildeΓ =
        N.fromTildeΓ ≫ cokernel.π f := Scheme.Modules.fromTildeΓNatTrans.naturality (cokernel.π f)
    rw [np]
    simp only [e, Iso.trans_hom, cokernel.mapIso_hom,
      PreservesCokernel.π_iso_hom_assoc, cokernel.map, cokernel.π_desc, asIso_hom]
  have normalized : T.map (cokernelComparison f G) = e.hom ≫ inv (cokernel f).fromTildeΓ := by
    apply (cancel_mono (cokernel f).fromTildeΓ).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, comm]
  haveI : IsIso (T.map (cokernelComparison f G)) := by rw [normalized]; infer_instance
  exact isIso_of_reflects_iso (cokernelComparison f G) T

/-- Evaluation on an actual open preserves zero native module maps. -/
private theorem affineEvaluation_preservesZero (X : Scheme.{u}) (U : X.Opens) :
    (SheafOfModules.evaluation X.ringCatSheaf (op U)).PreservesZeroMorphisms where
  map_zero := by intro M N; rfl

/-- Affine sections preserve the canonical cokernel of an arbitrary quasi-coherent module map. -/
theorem affine_cokernelComparison_isIso {X : Scheme.{u}} (U : X.affineOpens)
    {M N : X.Modules} (f : M ⟶ N)
    (qcM : IsQuasiCoherentModule M) (qcN : IsQuasiCoherentModule N) :
    letI := affineEvaluation_preservesZero X U.1
    IsIso (cokernelComparison f (SheafOfModules.evaluation X.ringCatSheaf (op U.1))) := by
  let F := restrictFunctor U.property.fromSpec
  let G := moduleSpecΓFunctor (R := Γ(X, U.1))
  let E := SheafOfModules.evaluation X.ringCatSheaf (op U.1)
  letI : G.PreservesZeroMorphisms := moduleSpecΓ_preservesZero Γ(X, U.1)
  letI : E.PreservesZeroMorphisms := affineEvaluation_preservesZero X U.1
  have qcFM : IsQuasiCoherentModule (F.obj M) :=
    (affineQuasiCoherent_iff_essImage _ _).mpr (qcM U)
  have qcFN : IsQuasiCoherentModule (F.obj N) :=
    (affineQuasiCoherent_iff_essImage _ _).mpr (qcN U)
  haveI : IsIso (cokernelComparison (F.map f) G) := spectrum_cokernelComparison_isIso (F.map f) qcFM qcFN
  have comparison_comp : cokernelComparison f (F ⋙ G) =
      cokernelComparison (F.map f) G ≫ G.map (cokernelComparison f F) := by
    apply (cancel_epi (cokernel.π ((F ⋙ G).map f))).1
    rw [π_comp_cokernelComparison]
    change G.map (F.map (cokernel.π f)) =
      cokernel.π (G.map (F.map f)) ≫ cokernelComparison (F.map f) G ≫ G.map (cokernelComparison f F)
    rw [π_comp_cokernelComparison_assoc, ← G.map_comp, π_comp_cokernelComparison]
  haveI : IsIso (cokernelComparison f (F ⋙ G)) := by rw [comparison_comp]; infer_instance
  letI : PreservesColimit (parallelPair f 0) (F ⋙ G) :=
    PreservesCokernel.of_iso_comparison (G := F ⋙ G) (f := f)
  let e : F ⋙ G ≅ E := NatIso.ofComponents
    (fun M => affineModuleSectionsIso U.property M) (fun g => affineModuleSectionsIso_naturality U.property g)
  letI : PreservesColimit (parallelPair f 0) E := preservesColimit_of_natIso _ e
  infer_instance

/-- Affine sections identify the native cokernel with the actual target whenever its canonical descended map is invertible. -/
def affineCokernelDescIso {X : Scheme.{u}} {E M N : X.Modules}
    (i : E ⟶ M) (p : M ⟶ N) (hi : i ≫ p = 0)
    (qcE : IsQuasiCoherentModule E) (qcM : IsQuasiCoherentModule M)
    [IsIso (cokernel.desc i p hi)] (U : X.affineOpens) :
    cokernel (i.val.app (op U.1)) ≅ N.val.obj (op U.1) := by
  let G := SheafOfModules.evaluation X.ringCatSheaf (op U.1)
  letI : G.PreservesZeroMorphisms := affineEvaluation_preservesZero X U.1
  letI := affine_cokernelComparison_isIso U i qcE qcM
  exact asIso (cokernelComparison i G) ≪≫ G.mapIso (asIso (cokernel.desc i p hi))

/-- The affine cokernel comparison retains the original section projection. -/
theorem affineCokernelDescIso_projection {X : Scheme.{u}} {E M N : X.Modules}
    (i : E ⟶ M) (p : M ⟶ N) (hi : i ≫ p = 0)
    (qcE : IsQuasiCoherentModule E) (qcM : IsQuasiCoherentModule M)
    [IsIso (cokernel.desc i p hi)] (U : X.affineOpens) :
    cokernel.π (i.val.app (op U.1)) ≫ (affineCokernelDescIso i p hi qcE qcM U).hom =
      p.val.app (op U.1) := by
  let G := SheafOfModules.evaluation X.ringCatSheaf (op U.1)
  letI : G.PreservesZeroMorphisms := affineEvaluation_preservesZero X U.1
  change cokernel.π (G.map i) ≫ (cokernelComparison i G ≫ G.map (cokernel.desc i p hi)) = G.map p
  rw [π_comp_cokernelComparison_assoc, ← G.map_comp, cokernel.π_desc]

/-- Ordinary isomorphism squares preserve the canonical cokernel-desc isomorphism. -/
theorem cokernelDesc_isIso_of_isoSquares {C : Type*} [Category C]
    [HasZeroMorphisms C] [HasCokernels C] {E M N E' M' N' : C}
    (i : E ⟶ M) (p : M ⟶ N) (hi : i ≫ p = 0)
    (i' : E' ⟶ M') (p' : M' ⟶ N') (hi' : i' ≫ p' = 0)
    (a : E ≅ E') (b : M ≅ M') (c : N ≅ N')
    (si : i ≫ b.hom = a.hom ≫ i') (sp : p ≫ c.hom = b.hom ≫ p')
    [IsIso (cokernel.desc i' p' hi')] : IsIso (cokernel.desc i p hi) := by
  let e := cokernel.mapIso i i' a b si
  have hπ : cokernel.π i ≫ e.hom = b.hom ≫ cokernel.π i' := by
    simp only [e, cokernel.mapIso_hom, cokernel.map, cokernel.π_desc]
  have h : e.hom ≫ cokernel.desc i' p' hi' = cokernel.desc i p hi ≫ c.hom := by
    apply (cancel_epi (cokernel.π i)).1
    calc
      cokernel.π i ≫ (e.hom ≫ cokernel.desc i' p' hi') =
          (cokernel.π i ≫ e.hom) ≫ cokernel.desc i' p' hi' := (Category.assoc _ _ _).symm
      _ = b.hom ≫ p' := by rw [hπ, Category.assoc, cokernel.π_desc]
      _ = p ≫ c.hom := sp.symm
      _ = cokernel.π i ≫ (cokernel.desc i p hi ≫ c.hom) := by rw [cokernel.π_desc_assoc]
  exact IsIso.of_isIso_fac_right h.symm

/-- An actual cokernel isomorphism identifies the coefficient kernel with the original linear range. -/
private theorem module_kernel_eq_range {R : Type u} [Ring R]
    {E M N : ModuleCat.{u} R} (i : E ⟶ M) (p : M ⟶ N)
    (e : cokernel i ≅ N) (he : cokernel.π i ≫ e.hom = p) :
    LinearMap.ker p.hom = LinearMap.range i.hom := by
  let d := (ModuleCat.cokernelIsoRangeQuotient i).symm ≪≫ e
  have hπ : ModuleCat.ofHom (LinearMap.range i.hom).mkQ ≫ d.hom = p := by
    change ModuleCat.ofHom (LinearMap.range i.hom).mkQ ≫
      ((ModuleCat.cokernelIsoRangeQuotient i).inv ≫ e.hom) = p
    rw [← Category.assoc, ModuleCat.range_mkQ_cokernelIsoRangeQuotient_inv, he]
  have hx (x : M) : d.hom.hom ((LinearMap.range i.hom).mkQ x) = p.hom x :=
    congrArg (fun f : M ⟶ N => f.hom x) hπ
  have injective : Function.Injective d.hom.hom :=
    (ModuleCat.mono_iff_injective d.hom).mp inferInstance
  have hz (z : M ⧸ LinearMap.range i.hom) : d.hom.hom z = 0 ↔ z = 0 := by
    constructor
    · intro h
      exact injective (h.trans (map_zero d.hom.hom).symm)
    · rintro rfl
      exact map_zero _
  ext x
  change p.hom x = 0 ↔ x ∈ LinearMap.range i.hom
  rw [← hx x, hz]
  exact Submodule.Quotient.mk_eq_zero (LinearMap.range i.hom) (x := x)

/-- An invertible native cokernel comparison gives exactness on every actual affine section module. -/
theorem affine_kernel_eq_range_of_cokernelDesc_isIso {X : Scheme.{u}} {E M N : X.Modules}
    (i : E ⟶ M) (p : M ⟶ N) (hi : i ≫ p = 0)
    (qcE : IsQuasiCoherentModule E) (qcM : IsQuasiCoherentModule M)
    [IsIso (cokernel.desc i p hi)] (U : X.affineOpens) :
    LinearMap.ker (p.val.app (op U.1)).hom = LinearMap.range (i.val.app (op U.1)).hom :=
  module_kernel_eq_range (i.val.app (op U.1)) (p.val.app (op U.1))
    (affineCokernelDescIso i p hi qcE qcM U) (affineCokernelDescIso_projection i p hi qcE qcM U)

/-- The affine kernel of the original projection consists exactly of actual source-section values. -/
theorem affine_mem_kernel_iff {X : Scheme.{u}} {E M N : X.Modules}
    (i : E ⟶ M) (p : M ⟶ N) (hi : i ≫ p = 0)
    (qcE : IsQuasiCoherentModule E) (qcM : IsQuasiCoherentModule M)
    [IsIso (cokernel.desc i p hi)] (U : X.affineOpens) (x : M.val.obj (op U.1)) :
    p.val.app (op U.1) x = 0 ↔ ∃ y, i.val.app (op U.1) y = x := by
  change x ∈ LinearMap.ker (p.val.app (op U.1)).hom ↔ _
  rw [affine_kernel_eq_range_of_cokernelDesc_isIso i p hi qcE qcM U]
  rfl

/-- An ordinary cokernel isomorphism supplies the full universal property with the original projection. -/
private def cokernelCoforkIsColimit_of_iso {C : Type*} [Category C]
    [HasZeroMorphisms C] [HasCokernels C] {E M N : C}
    (i : E ⟶ M) (p : M ⟶ N) (hi : i ≫ p = 0)
    (e : cokernel i ≅ N) (he : cokernel.π i ≫ e.hom = p) :
    IsColimit (CokernelCofork.ofπ p hi) := by
  haveI : Epi p := by rw [← he]; infer_instance
  have fac {Z : C} (k : M ⟶ Z) (hk : i ≫ k = 0) :
      p ≫ (e.inv ≫ cokernel.desc i k hk) = k := by
    rw [← he, Category.assoc, Iso.hom_inv_id_assoc, cokernel.π_desc]
  exact CokernelCofork.IsColimit.ofπ p hi (fun {_} k hk => e.inv ≫ cokernel.desc i k hk)
    (fun {_} k hk => fac k hk) (by
      intro Z k hk m hm
      apply (cancel_epi p).1
      exact hm.trans (fac k hk).symm)

/-- The actual affine projection has the full coefficient-module cokernel universal property. -/
def affineCokernelIsColimit {X : Scheme.{u}} {E M N : X.Modules}
    (i : E ⟶ M) (p : M ⟶ N) (hi : i ≫ p = 0)
    (qcE : IsQuasiCoherentModule E) (qcM : IsQuasiCoherentModule M)
    [IsIso (cokernel.desc i p hi)] (U : X.affineOpens) :
    IsColimit (CokernelCofork.ofπ (f := i.val.app (op U.1)) (p.val.app (op U.1))
      (by exact congrArg (fun f : E ⟶ N => f.val.app (op U.1)) hi)) :=
  cokernelCoforkIsColimit_of_iso (i.val.app (op U.1)) (p.val.app (op U.1)) _
    (affineCokernelDescIso i p hi qcE qcM U) (affineCokernelDescIso_projection i p hi qcE qcM U)

/-- Bijectivity on the original affine section modules makes a native module-sheaf map invertible. -/
private theorem native_isIso_of_affine_bijective {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (h : ∀ U : X.affineOpens, Function.Bijective (f.val.app (op U.1)).hom) :
    IsIso f := by
  have basis : TopologicalSpace.Opens.IsBasis (Set.range (fun U : X.affineOpens => U.1)) := by
    simpa only [Subtype.range_coe_subtype] using X.isBasis_affineOpens
  haveI : Mono f := by
    constructor
    intro P a b hab
    apply (Scheme.Modules.toPresheaf X).map_injective
    apply TopCat.Sheaf.hom_ext P.presheaf ⟨M.presheaf, M.isSheaf⟩ basis
    intro U
    ext x
    apply (h U).1
    exact congrArg (fun k : P ⟶ N => k.val.app (op U.1) x) hab
  haveI : Epi f := by
    constructor
    intro P a b hab
    apply (Scheme.Modules.toPresheaf X).map_injective
    apply TopCat.Sheaf.hom_ext N.presheaf ⟨P.presheaf, P.isSheaf⟩ basis
    intro U
    ext x
    obtain ⟨y, rfl⟩ := (h U).2 x
    exact congrArg (fun k : M ⟶ P => k.val.app (op U.1) y) hab
  exact isIso_of_mono_of_epi f

/-- Ordinary affine section exactness and surjectivity imply the native global cokernel identification. -/
theorem cokernelDesc_isIso_of_affine_exact {X : Scheme.{u}} {E M N : X.Modules}
    (i : E ⟶ M) (p : M ⟶ N) (hi : i ≫ p = 0)
    (qcE : IsQuasiCoherentModule E) (qcM : IsQuasiCoherentModule M)
    (surjective : ∀ U : X.affineOpens, Function.Surjective (p.val.app (op U.1)).hom)
    (exactness : ∀ U : X.affineOpens,
      LinearMap.ker (p.val.app (op U.1)).hom = LinearMap.range (i.val.app (op U.1)).hom) :
    IsIso (cokernel.desc i p hi) := by
  apply native_isIso_of_affine_bijective (cokernel.desc i p hi)
  intro U
  let G := SheafOfModules.evaluation X.ringCatSheaf (op U.1)
  letI : G.PreservesZeroMorphisms := affineEvaluation_preservesZero X U.1
  have he : Function.Exact (G.map i).hom (G.map p).hom := LinearMap.exact_iff.mpr (exactness U)
  have hc : IsColimit (CokernelCofork.ofπ (G.map p)
      (by rw [← G.map_comp, hi, G.map_zero])) :=
    ModuleCat.isColimitCokernelCofork (G.map i) (G.map p) he (surjective U)
  haveI := cokernelDesc_isIso_of_isColimit (G.map i) (G.map p) _ hc
  haveI := affine_cokernelComparison_isIso U i qcE qcM
  haveI : IsIso (G.map (cokernel.desc i p hi)) :=
    IsIso.of_isIso_fac_left (cokernelComparison_desc G i p hi)
  haveI : IsIso ((cokernel.desc i p hi).val.app (op U.1)) :=
    inferInstanceAs (IsIso (G.map (cokernel.desc i p hi)))
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

end SHIGURE.SchemeDescent.FppfModuleCokernelExactness
