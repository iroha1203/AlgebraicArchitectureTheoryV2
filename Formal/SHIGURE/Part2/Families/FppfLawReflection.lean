import Formal.SHIGURE.Part2.Families.SchemeRealizations
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # Fppf reflection for written Laws and prescribed rank

The affine-section comparisons are normalized by the actual sheaf pullback
unit. Faithful flatness detects every tensor evaluation and every scalar
extension test of a polynomial Law; no bases are chosen.
-/

namespace SHIGURE.RealizationFamilies

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent TensorRealization
open scoped TensorProduct

noncomputable section

universe u v

variable {k : Type u} [CommRing k] {sig : Signature.{u}}

/-- API for written tensor Laws: faithful flat coefficient extension detects
all input tensors, with no freeness hypothesis on the carriers. -/
theorem TensorLaw.holds_of_faithfullyFlat {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S]
    (law : TensorLaw R sig) (A : TensorStructure R sig)
    (h : (law.mapScalars (algebraMap R S)).holds (extendStructure R S A)) :
    law.holds A := by
  apply LinearMap.ext
  intro x
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S)
    (law.target.module A)
  change (1 : S) ⊗ₜ[R] law.left.eval A x = (1 : S) ⊗ₜ[R] law.right.eval A x
  change (law.left.mapScalars (algebraMap R S)).eval (extendStructure R S A) =
    (law.right.mapScalars (algebraMap R S)).eval (extendStructure R S A) at h
  rw [eval_mapScalars_eq_extendShapeMap, eval_mapScalars_eq_extendShapeMap] at h
  have evaluated := LinearMap.congr_fun h
    (shapeBaseChange A law.source ((1 : S) ⊗ₜ[R] x))
  rw [extendShapeMap_unit, extendShapeMap_unit] at evaluated
  exact (shapeBaseChange (R := S) A law.target).injective evaluated

/-- API for universal polynomial Laws: every scalar test is detected by
its faithfully flat base change. No finite rank or coordinate choice is used. -/
theorem PolynomialLaw.holds_of_faithfullyFlat {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] [Module.FaithfullyFlat R B]
    {ss : List sig.SortType} {s : sig.SortType} (law : PolynomialLaw k sig ss s)
    (c : k →+* R) (A : TensorStructure R sig)
    (h : law.Holds ((algebraMap R B).comp c) (extendStructure R B A)) :
    law.Holds c A := by
  intro S _ _ x
  let T := S ⊗[R] B
  letI : Algebra B T := (Algebra.TensorProduct.includeRight : B →ₐ[R] T).toRingHom.toAlgebra
  letI : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq
    (fun r => (Algebra.TensorProduct.includeRight.commutes r).symm)
  have direct : law.Holds ((algebraMap R T).comp c) (extendStructure R T A) := by
    have stage := law.holds_baseChange (S := T) ((algebraMap R B).comp c)
      (extendStructure R B A) h
    have same : (algebraMap B T).comp ((algebraMap R B).comp c) =
        (algebraMap R T).comp c := RingHom.ext fun a =>
      (IsScalarTower.algebraMap_apply R B T (c a)).symm
    rw [same] at stage
    exact (law.holds_iff_of_iso _
      (structureScalarTower (k := R) (R := B) (S := T) A)).mp stage
  let e := structureScalarTower (k := R) (R := S) (S := T) A
  have stage := (law.holds_iff_of_iso ((algebraMap R T).comp c) e).mpr direct
  have same : (algebraMap S T).comp ((algebraMap R S).comp c) =
      (algebraMap R T).comp c := rfl
  rw [← same] at stage
  have equal := law.eval_eq_of_holds _ _ stage (fun i => (1 : T) ⊗ₜ[S] x i)
  rw [PolynomialTerm.eval_unit, PolynomialTerm.eval_unit] at equal
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := S) (B := T)
    ((extendStructure R S A).carrier s) equal

variable {X : Scheme.{u}}


/-- Auxiliary chart API: an affine source chart over an affine target
remains affine after restriction to a smaller affine target open. -/
private theorem affine_inter_preimage {Y : Scheme.{u}} (f : Y ⟶ X)
    {U W : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (hV : IsAffineOpen V) (inside : V ≤ f ⁻¹ᵁ U) (within : W ≤ U) :
    IsAffineOpen (V ⊓ f ⁻¹ᵁ W) := by
  have hW' : IsAffineOpen (hU.fromSpec ⁻¹ᵁ W) :=
    hW.preimage_of_isOpenImmersion hU.fromSpec (hU.opensRange_fromSpec.symm ▸ within)
  let a := f.appLE U V inside
  have affine : IsAffineOpen (hV.fromSpec ''ᵁ ((Spec.map a) ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ W))) :=
    (hW'.preimage (Spec.map a)).image_of_isOpenImmersion hV.fromSpec
  rw [← Scheme.Hom.comp_preimage, IsAffineOpen.SpecMap_appLE_fromSpec f hU hV inside,
    Scheme.Hom.comp_preimage, hV.fromSpec.image_preimage_eq_opensRange_inf,
    hV.opensRange_fromSpec] at affine
  exact affine

/-- Auxiliary chart API: a surjective map between affine charts of a flat
scheme morphism gives a faithfully flat actual section ring map. -/
private theorem appLE_faithfullyFlat {Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (onto : ∀ x ∈ U.1, ∃ y ∈ V.1, f y = x) :
    (f.appLE U.1 V.1 inside).hom.FaithfullyFlat := by
  let a := f.appLE U.1 V.1 inside
  have surjective : Surjective (Spec.map a) := by
    constructor
    intro x
    have hx : U.property.fromSpec x ∈ U.1 := U.property.range_fromSpec.le ⟨x, rfl⟩
    obtain ⟨y, hyV, hy⟩ := onto (U.property.fromSpec x) hx
    have hyRange : y ∈ Set.range V.property.fromSpec := by
      rw [V.property.range_fromSpec]
      exact hyV
    obtain ⟨z, hz⟩ := hyRange
    refine ⟨z, U.property.fromSpec.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,
      IsAffineOpen.SpecMap_appLE_fromSpec f U.property V.property inside,
      Scheme.Hom.comp_apply, hz, hy]
  exact (flat_and_surjective_SpecMap_iff a).1
    ⟨(HasRingHomProperty.Spec_iff (P := @Flat)).2
      (f.flat_appLE U.property V.property inside), surjective⟩

/-- A principal neighborhood of every point of an affine target chart
admits an affine source chart with a faithfully flat actual section map.
This API uses the openness and point lifting of the given fppf family. -/
theorem fppf_faithfullyFlat_principal_neighborhood (cover : FppfCover.{u,v} X)
    (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    ∃ r : Γ(X, U.1), x ∈ X.basicOpen r ∧
      ∃ (i : cover.I₀) (V : (cover.X i).affineOpens)
        (inside : V.1 ≤ cover.f i ⁻¹ᵁ X.basicOpen r),
        ((cover.f i).appLE (X.basicOpen r) V.1 inside).hom.FaithfullyFlat := by
  let i := cover.idx x
  let f := cover.f i
  letI : Flat f := (cover.map_prop i).1
  letI : LocallyOfFinitePresentation f := (cover.map_prop i).2
  obtain ⟨y, hy⟩ := cover.covers x
  have hyU : y ∈ f ⁻¹ᵁ U.1 := by
    change f y ∈ U.1
    rwa [hy]
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    (cover.X i).isBasis_affineOpens.exists_subset_of_mem_open hyU (f ⁻¹ᵁ U.1).isOpen
  let image : X.Opens := ⟨f '' (V : Set (cover.X i)), f.isOpenMap _ V.isOpen⟩
  have hxImage : x ∈ image := ⟨y, hyV, hy⟩
  obtain ⟨r, hRImage, hxr⟩ := U.property.exists_basicOpen_le ⟨x, hxImage⟩ hx
  let W : X.affineOpens := ⟨X.basicOpen r, U.property.basicOpen r⟩
  let V' := V ⊓ f ⁻¹ᵁ W.1
  have hV' : IsAffineOpen V' := affine_inter_preimage f U.property W.property hV hVU
    (X.basicOpen_le r)
  refine ⟨r, hxr, i, ⟨V', hV'⟩, inf_le_right, ?_⟩
  apply appLE_faithfullyFlat f W ⟨V', hV'⟩ inf_le_right
  intro t ht
  obtain ⟨y', hy'V, hy'⟩ := hRImage ht
  refine ⟨y', ⟨hy'V, ?_⟩, hy'⟩
  change f y' ∈ W.1
  rwa [hy']

/-- Lemma 6.2 API: written Laws are reflected by actual pullback along
an arbitrary fppf family. Polynomial Laws retain every scalar test. -/
theorem satisfiesSchemeLaws_of_fppf_cover (P : AffineLawPresentation k sig)
    (cover : FppfCover.{u,v} X) (b : X ⟶ Spec (CommRingCat.of k))
    (A : QuasiCoherentSchemeTensorStructure X sig)
    (h : ∀ i, SatisfiesSchemeLaws P (cover.f i ≫ b)
      (schemeStructurePullback (cover.f i) A).obj) :
    SatisfiesSchemeLaws P b A.obj := by
  intro U
  let I := {r : Γ(X, U.1) // ∃ (i : cover.I₀) (V : (cover.X i).affineOpens)
    (inside : V.1 ≤ cover.f i ⁻¹ᵁ X.basicOpen r),
    ((cover.f i).appLE (X.basicOpen r) V.1 inside).hom.FaithfullyFlat}
  let r : I → Γ(X, U.1) := Subtype.val
  have covers : Ideal.span (Set.range r) = ⊤ := by
    apply U.property.self_le_iSup_basicOpen_iff.mp
    intro x hx
    obtain ⟨a, hxa, ha⟩ := fppf_faithfullyFlat_principal_neighborhood cover U x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a, ⟨⟨a, ha⟩, rfl⟩⟩, hxa⟩
  apply schemeLaws_on_affine_of_principal_cover P b A.obj A.property U r covers
  intro j
  obtain ⟨i, V, inside, faithful⟩ := j.property
  let W : X.affineOpens := ⟨X.basicOpen j.val, U.property.basicOpen j.val⟩
  let f := cover.f i
  letI : Algebra Γ(X, W.1) Γ(cover.X i, V.1) := (f.appLE W.1 V.1 inside).hom.toAlgebra
  letI : Module.FaithfullyFlat Γ(X, W.1) Γ(cover.X i, V.1) :=
    RingHom.faithfullyFlat_algebraMap_iff.mp faithful
  let e := schemeStructurePullbackSectionsIso f A W V inside
  have coefficients : (algebraMap Γ(X, W.1) Γ(cover.X i, V.1)).comp
      (sectionBaseMap b W.1) = sectionBaseMap (f ≫ b) V.1 :=
    sectionBaseMap_appLE f b inside
  refine ⟨fun l => ?_, fun l => ?_⟩
  · apply TensorLaw.holds_of_faithfullyFlat (S := Γ(cover.X i, V.1))
    apply (TensorLaw.holds_iff_of_iso _ e).mpr
    rw [tensorLaw_mapScalars_comp, coefficients]
    exact (h i).tensor V l
  · apply PolynomialLaw.holds_of_faithfullyFlat (B := Γ(cover.X i, V.1))
    apply ((P.polynomialLaw l).holds_iff_of_iso _ e).mpr
    rw [coefficients]
    exact (h i).polynomial V l

/-- Lemma 6.2 API: the finite rank and written Law property of an actual
quasi-coherent structure is equivalent to that on every fppf component. -/
theorem schemeRealizationProperty_iff_fppf_cover (P : AffineLawPresentation k sig)
    (rank : sig.SortType → ℕ) (cover : FppfCover.{u,v} X)
    (b : X ⟶ Spec (CommRingCat.of k))
    (A : QuasiCoherentSchemeTensorStructure X sig) :
    schemeRealizationProperty P rank b A.obj ↔
      ∀ i, schemeRealizationProperty P rank (cover.f i ≫ b)
        (schemeStructurePullback (cover.f i) A).obj := by
  constructor
  · intro h i
    exact ⟨fun s => (h.1 s).pullback, h.2.pullback (cover.f i)⟩
  · intro h
    refine ⟨fun s => ?_, satisfiesSchemeLaws_of_fppf_cover P cover b A (fun i => (h i).2)⟩
    exact isFiniteLocallyFreeOfRank_of_fppfCover cover (A.property s) (fun i => (h i).1 s)

end

end SHIGURE.RealizationFamilies
