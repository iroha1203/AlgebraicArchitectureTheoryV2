import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelAffineImage
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelCoordinates
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelMinors
import Formal.SHIGURE.Part2.MinimalScheme.HomBundle

/-!
# Constant rank and the local image of a Hankel map

Condition 1 of Theorem 23.10 is expressed by ideals of minors on an
affine open cover. An invertible minor refines the cover, and the
Schur calculation identifies the actual image sheaf over that chart.

## Implementation notes

The two fixed frames belong to the ambient free modules of short
inputs and outputs. In the forward direction the coordinates of the
image sheaf come from a local pivot. In the converse direction the
coordinates of a prescribed-rank state sheaf come from Part 2 on a
neighbourhood of the point under consideration.
-/

namespace SHIGURE.MinimalScheme.HankelChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent SHIGURE.RepairCharts

noncomputable section

universe u

variable {X : Scheme.{u}} {M N : X.Modules} {m n r : ℕ}
variable (α : M ≅ freeModule X m) (β : N ≅ freeModule X n) (f : M ⟶ N)

/-- The sheaf version of the two minor ideals. On an affine neighbourhood
of each point the upper minors vanish in the ring itself and the minors
of order `r` generate the unit ideal. -/
def MinorCondition (r : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ MinorRank (framedMatrix α β f U.1) r

/-- The ideal test is equivalent to covering the scheme by valid pivot
charts. A chosen minor only needs to avoid the given prime before shrinking. -/
theorem minorCondition_iff_pivots :
    MinorCondition α β f r ↔ ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ p : Pivot (Fin n) (Fin m) r, p.Valid (framedMatrix α β f U.1) := by
  constructor
  · intro h x
    obtain ⟨V, hx, hv⟩ := h x
    let q := V.property.primeIdealOf ⟨x, hx⟩
    obtain ⟨p, hp⟩ := hv.exists_pivot q.asIdeal q.isPrime.ne_top
    let a := (p.block (framedMatrix α β f V.1)).det
    let U := X.affineBasicOpen (U := V) a
    have hxU : x ∈ U.1 := by
      have mem : V.property.fromSpec q ∈ U.1 :=
        (V.property.fromSpec_image_basicOpen a).le ⟨q, hp, rfl⟩
      have eq : V.property.fromSpec q = x := V.property.fromSpec_primeIdealOf ⟨x, hx⟩
      exact eq ▸ mem
    let hUV : U.1 ≤ V.1 := X.basicOpen_le a
    let φ := (X.presheaf.map (homOfLE hUV).op).hom
    letI : Algebra Γ(X, V.1) Γ(X, U.1) := φ.toAlgebra
    letI : IsLocalization.Away a Γ(X, U.1) := V.property.isLocalization_basicOpen a
    refine ⟨U, hxU, p, ?_⟩
    rw [← framedMatrix_restrict α β f hUV]
    refine ⟨?_, hv.higher.map φ⟩
    have eq : φ a = (p.block ((framedMatrix α β f V.1).map φ)).det :=
      φ.map_det (p.block (framedMatrix α β f V.1))
    rw [← eq]
    exact IsLocalization.Away.algebraMap_isUnit a
  · intro h x
    obtain ⟨U, hx, p, hp⟩ := h x
    exact ⟨U, hx, minorRank_of_pivot hp⟩

/-- A fixed ambient frame supplies quasi-coherence and finite local freeness. -/
theorem frame_finite (e : M ≅ freeModule X m) : IsFiniteLocallyFreeModule M := by
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  obtain ⟨L, hl, ⟨i⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp
    (freeModule_isFiniteLocallyFree X m) U
  exact ⟨L, hl, ⟨i ≪≫ (Scheme.Modules.restrictFunctor U.property.fromSpec).mapIso e.symm⟩⟩

/-- Equality of framed matrices is equivalent to equality of the actual
section maps, including on non-reduced affine opens. -/
theorem framedMatrix_eq_iff (g : M ⟶ N) (U : X.Opens) :
    framedMatrix α β f U = framedMatrix α β g U ↔
      f.val.app (op U) = g.val.app (op U) := by
  rw [← Matrix.toLin'.injective.eq_iff, framedMatrix_toLin, framedMatrix_toLin,
    ((portSections α U).arrowCongr (portSections β U)).injective.eq_iff]
  exact ⟨fun h => ModuleCat.hom_ext h, fun h => congrArg ModuleCat.Hom.hom h⟩

/-- Equations of sheaf maps between the fixed free modules can be checked
on a cover by ordinary matrix equations over the section rings. -/
theorem eq_of_framedMatrix (g : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      framedMatrix α β f U.1 = framedMatrix α β g U.1) : f = g := by
  apply moduleHom_eq_of_open_pullbacks
  intro x
  obtain ⟨U, hx, hU⟩ := h x
  refine ⟨Spec Γ(X, U.1), U.property.fromSpec, U.property.primeIdealOf ⟨x, hx⟩,
    inferInstance, U.property.fromSpec_primeIdealOf ⟨x, hx⟩, ?_⟩
  apply map_eq_of_natIso (Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec)
  have hM := (frame_finite α).quasiCoherent
  have hN := (frame_finite β).quasiCoherent
  apply (cancel_epi (affineSectionsTildeIso M hM U).hom).1
  rw [← affineSectionsTildeIso_naturality f hM hN U,
    ← affineSectionsTildeIso_naturality g hM hN U, (framedMatrix_eq_iff α β f g U.1).mp hU]

/-- The zero map has zero matrix on every open. -/
theorem framedMatrix_zero (U : X.Opens) :
    framedMatrix α β 0 U = 0 := by
  apply Matrix.toLin'.injective
  rw [framedMatrix_toLin, map_zero]
  exact map_zero ((portSections α U).arrowCongr (portSections β U))

/-- At rank zero Condition 1 is exactly the vanishing of the sheaf map. -/
theorem minorCondition_zero_iff : MinorCondition α β f 0 ↔ f = 0 := by
  constructor
  · intro h
    apply eq_of_framedMatrix α β
    intro x
    obtain ⟨U, hx, hu⟩ := h x
    exact ⟨U, hx, (minorRank_zero_iff _).mp hu |>.trans (framedMatrix_zero α β U.1).symm⟩
  · rintro rfl x
    obtain ⟨U, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
    exact ⟨U, hx, (minorRank_zero_iff _).mpr (framedMatrix_zero α β U.1)⟩

/-- The chart formulas become split maps of the original affine section modules.
The comparison with the restricted categorical image uses quasi-coherence
only of the framed ambient modules. -/
theorem affine_split_of_pivot (U : X.affineOpens) {p : Pivot (Fin n) (Fin m) r}
    (h : p.Valid (framedMatrix α β f U.1)) :
    let F := Scheme.Modules.restrictFunctor U.property.fromSpec
    Nonempty ((tilde.functor Γ(X, U.1)).obj (ModuleCat.of Γ(X, U.1) (Fin r → Γ(X, U.1))) ≅
      F.obj (image f)) ∧ (∃ l, l ≫ F.map (factorThruImage f) = 𝟙 _) ∧
        (∃ k, F.map (image.ι f) ≫ k = 𝟙 _) := by
  let A := framedMatrix α β f U.1
  let a := portSections α U.1
  let b := portSections β U.1
  let V := ModuleCat.of Γ(X, U.1) (Fin r → Γ(X, U.1))
  let u : M.val.obj (op U.1) ⟶ V :=
    ModuleCat.ofHom (R := Γ(X, U.1)) ((Matrix.toLin' (projection p A)).comp a.toLinearMap)
  let v : V ⟶ N.val.obj (op U.1) :=
    ModuleCat.ofHom (R := Γ(X, U.1)) (b.symm.toLinearMap.comp (Matrix.toLin' (inclusion p A)))
  let l : V ⟶ M.val.obj (op U.1) :=
    ModuleCat.ofHom (R := Γ(X, U.1)) (a.symm.toLinearMap.comp (Matrix.toLin' (rightInverse p A)))
  let k : N.val.obj (op U.1) ⟶ V :=
    ModuleCat.ofHom (R := Γ(X, U.1)) ((Matrix.toLin' (retraction p)).comp b.toLinearMap)
  refine affine_image_of_split f (frame_finite α).quasiCoherent
    (frame_finite β).quasiCoherent U V u v l k ?_ ?_ ?_
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Matrix.toLin' (projection p A)
      (a (a.symm (Matrix.toLin' (rightInverse p A) x))) = x
    rw [LinearEquiv.apply_symm_apply, ← Matrix.toLin'_mul_apply,
      projection_rightInverse h, Matrix.toLin'_one, LinearMap.id_apply]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Matrix.toLin' (retraction p)
      (b (b.symm (Matrix.toLin' (inclusion p A) x))) = x
    rw [LinearEquiv.apply_symm_apply, ← Matrix.toLin'_mul_apply,
      retraction_inclusion h, Matrix.toLin'_one, LinearMap.id_apply]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change b.symm (Matrix.toLin' (inclusion p A) (Matrix.toLin' (projection p A) (a x))) = _
    rw [← Matrix.toLin'_mul_apply, inclusion_projection h, framedMatrix_toLin]
    change b.symm (b ((f.val.app (op U.1)).hom (a.symm (a x)))) = _
    rw [a.symm_apply_apply, b.symm_apply_apply]

/-- On a pivot cover the actual image is finite locally free of the
prescribed rank. This conclusion includes the rank-zero case. -/
theorem image_rank_of_minors (h : MinorCondition α β f r) :
    IsFiniteLocallyFreeOfRank (image f) r := by
  choose U hx p hp using (minorCondition_iff_pivots α β f).mp h
  have cover : (⨆ x, (U x).1) = ⊤ :=
    top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  apply IsFiniteLocallyFreeOfRank.of_affineCover U cover
  · intro x
    refine ⟨ModuleCat.of Γ(X, (U x).1) (Fin r → Γ(X, (U x).1)), ?_,
      (affine_split_of_pivot α β f (U x) (hp x)).1⟩
    exact CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
      ⟨inferInstance, inferInstance⟩
  · intro x
    refine ⟨ModuleCat.of Γ(X, (U x).1) (Fin r → Γ(X, (U x).1)),
      (affine_split_of_pivot α β f (U x) (hp x)).1, fun q => ?_⟩
    letI : Nontrivial Γ(X, (U x).1) := q.nontrivial
    simp [Module.rankAtStalk_eq_finrank_of_free]

/-- A local splitting of the image inclusion produces an epimorphic dual
on the whole scheme. This argument uses the pullback comparison for the
dual of a finite locally free sheaf from Lemma 23.8. -/
theorem image_dual_epi_of_minors (h : MinorCondition α β f r) :
    Epi (dualMap (image.ι f)) := by
  let E := image f
  have hE : IsFiniteLocallyFreeModule E := (image_rank_of_minors α β f h).1
  have hN := frame_finite β
  constructor
  intro P a b hab
  apply moduleHom_eq_of_open_pullbacks
  intro x
  obtain ⟨U, hx, p, hp⟩ := (minorCondition_iff_pivots α β f).mp h x
  obtain ⟨l, hl⟩ := (affine_split_of_pivot α β f U hp).2.2
  let i := U.property.fromSpec
  let F := Scheme.Modules.pullback i
  let e := Scheme.Modules.restrictFunctorIsoPullback i
  refine ⟨Spec Γ(X, U.1), i, U.property.primeIdealOf ⟨x, hx⟩, inferInstance,
    U.property.fromSpec_primeIdealOf ⟨x, hx⟩, ?_⟩
  let k : F.obj N ⟶ F.obj E := e.inv.app N ≫ l ≫ e.hom.app E
  have hk : F.map (image.ι f) ≫ k = 𝟙 _ := by
    unfold k
    rw [← Category.assoc, e.inv.naturality, Category.assoc,
      ← Category.assoc _ l, hl, Category.id_comp, Iso.inv_hom_id_app]
  have hd : dualMap k ≫ dualMap (F.map (image.ι f)) = 𝟙 _ := by
    rw [← dualMap_comp, hk, dualMap_id]
  letI : Epi (dualMap (F.map (image.ι f))) := epi_of_epi_fac hd
  letI : Epi (F.map (dualMap (image.ι f))) := by
    apply (epi_comp_iff_of_isIso _ (dualModulePullbackIso i E hE).hom).mp
    rw [dualModulePullbackIso_naturality i (image.ι f) hE hN]
    infer_instance
  apply (cancel_epi (F.map (dualMap (image.ι f)))).1
  rw [← F.map_comp, ← F.map_comp, hab]

/-- Finite projectivity of sections on a chosen affine open is transported
from the given affine tilde presentation. -/
theorem affineSections_finiteLocallyFree (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (U : X.affineOpens) :
    CoefficientDescent.FiniteLocallyFree Γ(X, U.1) (E.val.obj (op U.1)) := by
  obtain ⟨V, hV, ⟨e⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hE U
  let i := (affinePresentationSectionsIso U.property E V e).toLinearEquiv
  letI := hV.finitePresentation
  letI := hV.projective
  exact CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
    ⟨Module.Finite.equiv i, Module.Projective.of_equiv i⟩

/-- The affine observation map is split injective once its actual sheaf dual
is epi and the two endpoint sheaves are finite locally free. -/
theorem affine_observation_retraction {E : X.Modules} (o : E ⟶ N)
    (hE : IsFiniteLocallyFreeModule E) (hN : IsFiniteLocallyFreeModule N) [Epi (dualMap o)]
    (U : X.affineOpens) :
    ∃ l : N.val.obj (op U.1) →ₗ[Γ(X, U.1)] E.val.obj (op U.1),
      l.comp (o.val.app (op U.1)).hom = LinearMap.id := by
  have hfin := affineSections_finiteLocallyFree E hE U
  letI := hfin.finitePresentation
  letI := hfin.projective
  apply MinimalRing.exists_retraction_of_dualMap_surjective (R := Γ(X, U.1))
  intro y
  obtain ⟨u, hu⟩ := (dualAffineSectionsEquiv E hE U).surjective y
  obtain ⟨v, hv⟩ := affineSections_surjective_of_epi (dualMap o)
    (dualModule_isFiniteLocallyFree N hN).quasiCoherent
    (dualModule_isFiniteLocallyFree E hE).quasiCoherent U u
  refine ⟨dualAffineSectionsEquiv N hN U v, ?_⟩
  have he : dualAffineSectionsEquiv E hE U (((dualMap o).val.app (op U.1)).hom v) =
      LinearMap.dualMap (R := Γ(X, U.1)) (o.val.app (op U.1)).hom
        (dualAffineSectionsEquiv N hN U v) :=
    LinearMap.congr_fun (dualAffineSectionsEquiv_naturality o hE hN U) v
  rw [hv] at he
  exact he.symm.trans hu

/-- A bounded reach epimorphism followed by an observation with epimorphic
dual satisfies the two determinantal ideal conditions. The intermediate
sheaf need only be locally free of the prescribed rank. -/
theorem minorCondition_of_factors {E : X.Modules}
    (a : M ⟶ E) (b : E ⟶ N) [Epi a] [Epi (dualMap b)]
    (hE : IsFiniteLocallyFreeOfRank E r) :
    MinorCondition α β (a ≫ b) r := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := exists_affineCoefficientBasis_of_rank E r hE x
  refine ⟨U, hx, ?_⟩
  letI := Module.Free.of_basis e
  let P := portSections α U.1
  let Q := portSections β U.1
  let R : M.val.obj (op U.1) →ₗ[Γ(X, U.1)] E.val.obj (op U.1) := (a.val.app (op U.1)).hom
  let O : E.val.obj (op U.1) →ₗ[Γ(X, U.1)] N.val.obj (op U.1) := (b.val.app (op U.1)).hom
  have ha := affineSections_surjective_of_epi a (frame_finite α).quasiCoherent
    hE.1.quasiCoherent U
  obtain ⟨s, hs⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  obtain ⟨t, ht⟩ := affine_observation_retraction b hE.1 (frame_finite β) U
  have hm : framedMatrix α β (a ≫ b) U.1 =
      LinearMap.toMatrix' ((P.arrowCongr Q) (O.comp R)) := by
    apply Matrix.toLin'.injective
    rw [framedMatrix_toLin, Matrix.toLin'_toMatrix']
    rfl
  rw [hm, LinearEquiv.arrowCongr_comp _ e.equivFun, LinearMap.toMatrix'_comp]
  refine minorRank_of_split _ _ (LinearMap.toMatrix' ((Q.arrowCongr e.equivFun) t))
    (LinearMap.toMatrix' ((e.equivFun.arrowCongr P) s)) ?_ ?_
  · rw [← LinearMap.toMatrix'_comp, ← LinearEquiv.arrowCongr_comp, ht,
      ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro v
    exact e.equivFun.apply_symm_apply v
  · rw [← LinearMap.toMatrix'_comp, ← LinearEquiv.arrowCongr_comp, hs,
      ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro v
    exact e.equivFun.apply_symm_apply v

/-- Theorem 23.10, Condition 1 in terms of the actual sheaf image. -/
theorem minorCondition_iff_image :
    MinorCondition α β f r ↔
      IsFiniteLocallyFreeOfRank (image f) r ∧ Epi (dualMap (image.ι f)) := by
  constructor
  · exact fun h => ⟨image_rank_of_minors α β f h, image_dual_epi_of_minors α β f h⟩
  · rintro ⟨hr, he⟩
    letI := he
    have h := minorCondition_of_factors α β (factorThruImage f) (image.ι f) hr
    rwa [image.fac] at h

end

end SHIGURE.MinimalScheme.HankelChart
