import Formal.SHIGURE.Part2.Marked.ChartBasisOverlap
import Formal.SHIGURE.Part2.Marked.MarkedChartFullFaithfulness

/-! # Actual universal marked realizations on chart overlaps

The written coordinate transition specializes to a marking-preserving
isomorphism of normalized structures. Actual affine section comparison
and marked descent turn it into an isomorphism of the original universal
marked sheaves on the determinant overlap.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module SchemeDescent
open scoped TensorProduct ChangeOfRings
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- Scalar extension of an actual normalized marked isomorphism uses the
original tensor-extension comparison and preserves every named vector. -/
private theorem normalizedMap_marked_iso {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S]
    (I J : ChartIndex (sig := sig) generators rank) (f : R →ₐ[k] S)
    (A : NormalizedMarkedFreeRealization (R := R) k I P)
    (B : NormalizedMarkedFreeRealization (R := R) k J P)
    (e : B.val.realization ≅ A.val.realization)
    (marked : ∀ s x, e.hom.onSort s (B.val.marking s x) = A.val.marking s x) :
    ∃ d : (normalizedMap k J P f B).val.realization ≅
        (normalizedMap k I P f A).val.realization,
      ∀ s x, d.hom.onSort s ((normalizedMap k J P f B).val.marking s x) =
        (normalizedMap k I P f A).val.marking s x := by
  classical
  letI : Algebra R S := f.toRingHom.toAlgebra
  obtain ⟨eA, mA⟩ := normalizedMap_tensorComparison k I P f A
  obtain ⟨eB, mB⟩ := normalizedMap_tensorComparison k J P f B
  let d := eB.symm ≪≫ (TensorRealization.extendStructureFunctor R S sig).mapIso e ≪≫ eA
  refine ⟨d, fun s x => ?_⟩
  have columns : (d.hom.onSort s).comp ((normalizedMap k J P f B).val.marking s) =
      (normalizedMap k I P f A).val.marking s := by
    apply (Pi.basisFun S (Fin (generators s))).ext
    intro a
    simp only [Pi.basisFun_apply, LinearMap.comp_apply]
    let xR := (Pi.single a (1 : R) : Fin (generators s) → R)
    let xS := (Pi.single a (1 : S) : Fin (generators s) → S)
    have mapVector : (fun j => f (xR j)) = xS := by
      funext j
      simp [xR, xS, Pi.single_apply]
    have forward := mB s xR
    rw [mapVector] at forward
    have inverse : eB.inv.onSort s ((normalizedMap k J P f B).val.marking s xS) =
        (1 : S) ⊗ₜ[R] B.val.marking s xR := by
      rw [← forward]
      exact (tensorStructureIsoOnSort eB s).symm_apply_apply _
    change eA.hom.onSort s ((e.hom.onSort s).baseChange S
      (eB.inv.onSort s ((normalizedMap k J P f B).val.marking s xS))) = _
    rw [inverse, LinearMap.baseChange_tmul, marked]
    have h := mA s xR
    rw [mapVector] at h
    exact h
  exact LinearMap.congr_fun columns x

/-- Restriction of global functions retains the original fixed base
coefficients, with the canonical global spectrum interpretation. -/
private def globalSectionRestrictionAlgHom {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (U : T.Opens) :
    letI := schemeBaseAlgebra b
    letI : Algebra k Γ(T, U) := (sectionBaseMap b U).toAlgebra
    Γ(T, ⊤) →ₐ[k] Γ(T, U) := by
  letI := schemeBaseAlgebra b
  letI : Algebra k Γ(T, U) := (sectionBaseMap b U).toAlgebra
  refine { (T.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom with
    commutes' := ?_ }
  intro r
  rfl

/-- The affine classifier of the original universal pullback is the
restriction of the original scheme point's global coefficient map. -/
private theorem chartPointObject_sectionPoint {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k))
    (I : ChartIndex (sig := sig) generators rank)
    (f : Over.mk b ⟶ Over.mk (chartBase P generators rank I)) (U : T.affineOpens) :
    letI := schemeBaseAlgebra b
    letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
    schemeSelectedSectionChartPoint P generators rank
        (chartPointObject P generators rank I T b f).obj I
        (chartPointObject P generators rank I T b f).property U =
      (globalSectionRestrictionAlgHom b U.1).comp
        (schemeChartPoint P generators rank b I f.left f.w) := by
  let A := chartPointObject P generators rank I T b f
  have point := congrArg Discrete.as
    (chartClassifierFunctor_chartPointObject P generators rank I T b f)
  have geom : schemeSelectedChartHom P generators rank A.obj I A.property = f.left :=
    congrArg (fun q : Over.mk b ⟶ Over.mk (chartBase P generators rank I) => q.left) point
  have global := congrArg (schemeSpecRingHom (CommRingCat.of (ChartRing rank I P))) geom
  change schemeSpecRingHom _ (schemePointOfRingHom T _
    (schemeSelectedChartRingHom P generators rank A.obj I A.property)) = _ at global
  rw [schemeSpecRingHom_schemePointOfRingHom] at global
  have localEq := congrArg (fun q : ChartRing rank I P →+* Γ(T, ⊤) =>
    (T.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom.comp q) global
  have restrict := schemeSelectedChartRingHom_restrict P generators rank A.obj I A.property U
  letI := schemeBaseAlgebra b
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  apply AlgHom.ext
  intro r
  exact (ConcreteCategory.congr_hom restrict r).symm.trans (RingHom.congr_fun localEq r)

variable [Finite sig.SortType]

/-- On every test scheme, the written actual overlap transition gives
an original marking-preserving isomorphism of its two universal pullbacks.
The only equations supplied are the original geometric factorization maps. -/
def chartPointObjects_overlapIso {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k))
    (I J : ChartIndex (sig := sig) generators rank)
    (h : T ⟶ chartOverlap P generators rank I J)
    (fI : Over.mk b ⟶ Over.mk (chartBase P generators rank I))
    (fJ : Over.mk b ⟶ Over.mk (chartBase P generators rank J))
    (hI : h ≫ (overlapOpen P generators rank I J).ι = fI.left)
    (hJ : h ≫ (chartTransition P generators rank I J).hom ≫
      (overlapOpen P generators rank J I).ι = fJ.left) :
    (chartPointObject P generators rank J T b fJ).obj ≅
      (chartPointObject P generators rank I T b fI).obj := by
  let A := chartPointObject P generators rank I T b fI
  let B := chartPointObject P generators rank J T b fJ
  apply schemeMarkedIsoOfAffineSectionsIso P generators rank B.obj A.obj
  intro U
  letI := schemeBaseAlgebra b
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  obtain ⟨eGlobal, mGlobal⟩ := schemeOverlapMarkedComparison P generators rank
    b I J h fI.left fJ.left hI hJ fI.w fJ.w
  let pI := schemeChartPoint P generators rank b I fI.left fI.w
  let pJ := schemeChartPoint P generators rank b J fJ.left fJ.w
  let r := globalSectionRestrictionAlgHom b U.1
  have mapped := normalizedMap_marked_iso P generators rank I J r
    (realizationOfChartHom k I P pI) (realizationOfChartHom k J P pJ) eGlobal mGlobal
  have changedI : normalizedMap k I P r (realizationOfChartHom k I P pI) =
      realizationOfChartHom k I P
        (schemeSelectedSectionChartPoint P generators rank A.obj I A.property U) :=
    (chartPointEquiv_natural k I P r pI).symm.trans
      (congrArg (realizationOfChartHom k I P)
        (chartPointObject_sectionPoint P generators rank b I fI U).symm)
  have changedJ : normalizedMap k J P r (realizationOfChartHom k J P pJ) =
      realizationOfChartHom k J P
        (schemeSelectedSectionChartPoint P generators rank B.obj J B.property U) :=
    (chartPointEquiv_natural k J P r pJ).symm.trans
      (congrArg (realizationOfChartHom k J P)
        (chartPointObject_sectionPoint P generators rank b J fJ U).symm)
  rw [changedI, changedJ] at mapped
  obtain ⟨eMid, mMid⟩ := mapped
  obtain ⟨eA, mA⟩ := schemeSelectedSectionChartPoint_comparison P generators rank A.obj I A.property U
  obtain ⟨eB, mB⟩ := schemeSelectedSectionChartPoint_comparison P generators rank B.obj J B.property U
  let e := eB.symm ≪≫ eMid ≪≫ eA
  refine ⟨e, fun s x => ?_⟩
  change eA.hom.onSort s (eMid.hom.onSort s
    (eB.inv.onSort s ((schemeMarkedAffineSections P generators rank B.obj U).val.marking s x))) = _
  rw [← mB s x]
  change eA.hom.onSort s (eMid.hom.onSort s
    ((tensorStructureIsoOnSort eB s).symm ((tensorStructureIsoOnSort eB s) _))) = _
  rw [LinearEquiv.symm_apply_apply, mMid, mA]

/-- The actual chart transition identifies the two maps to the original
coefficient spectrum, in the order used by marked pullback. -/
theorem chartUniversalMarked_overlap_base
    (I J : ChartIndex (sig := sig) generators rank) :
    ((chartTransition P generators rank I J).hom ≫ (overlapOpen P generators rank J I).ι) ≫
        chartBase P generators rank J =
      (overlapOpen P generators rank I J).ι ≫ chartBase P generators rank I := by
  rw [Category.assoc]
  exact chartTransition_base P generators rank I J

/-- The original universal marked chart objects agree on the actual
written determinant overlap, through the actual coordinate transition. -/
def chartUniversalMarked_overlapIso
    (I J : ChartIndex (sig := sig) generators rank) :
    (schemeMarkedBaseCongrFunctor P generators rank
      (chartUniversalMarked_overlap_base P generators rank I J)).obj
        ((schemeMarkedPullback P generators rank
          ((chartTransition P generators rank I J).hom ≫ (overlapOpen P generators rank J I).ι)
          (chartBase P generators rank J)).obj (chartUniversalMarked P generators rank J)) ≅
      (schemeMarkedPullback P generators rank (overlapOpen P generators rank I J).ι
        (chartBase P generators rank I)).obj (chartUniversalMarked P generators rank I) := by
  let W := chartOverlap P generators rank I J
  let b := (overlapOpen P generators rank I J).ι ≫ chartBase P generators rank I
  let fI : Over.mk b ⟶ Over.mk (chartBase P generators rank I) :=
    Over.homMk (overlapOpen P generators rank I J).ι rfl
  let fJ : Over.mk b ⟶ Over.mk (chartBase P generators rank J) :=
    Over.homMk ((chartTransition P generators rank I J).hom ≫ (overlapOpen P generators rank J I).ι)
      (chartUniversalMarked_overlap_base P generators rank I J)
  exact chartPointObjects_overlapIso P generators rank b I J (𝟙 W) fI fJ
    (Category.id_comp _) (Category.id_comp _)

/-- The actual overlap comparison preserves the original named marking
maps as sheaf morphisms on the overlap scheme. -/
theorem chartUniversalMarked_overlapIso_marking
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    ((schemeMarkedPullback P generators rank
        ((chartTransition P generators rank I J).hom ≫ (overlapOpen P generators rank J I).ι)
        (chartBase P generators rank J)).obj (chartUniversalMarked P generators rank J)).obj.marking s ≫
      (chartUniversalMarked_overlapIso P generators rank I J).hom.hom.realization.hom.onSort s =
        ((schemeMarkedPullback P generators rank (overlapOpen P generators rank I J).ι
          (chartBase P generators rank I)).obj (chartUniversalMarked P generators rank I)).obj.marking s :=
  (chartUniversalMarked_overlapIso P generators rank I J).hom.hom.preserves s

/-- The inverse original overlap comparison preserves the same named
marking maps, so both directions are morphisms of the original marked data. -/
theorem chartUniversalMarked_overlapIso_inv_marking
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    ((schemeMarkedPullback P generators rank (overlapOpen P generators rank I J).ι
        (chartBase P generators rank I)).obj (chartUniversalMarked P generators rank I)).obj.marking s ≫
      (chartUniversalMarked_overlapIso P generators rank I J).inv.hom.realization.hom.onSort s =
        ((schemeMarkedPullback P generators rank
          ((chartTransition P generators rank I J).hom ≫ (overlapOpen P generators rank J I).ι)
          (chartBase P generators rank J)).obj (chartUniversalMarked P generators rank J)).obj.marking s :=
  (chartUniversalMarked_overlapIso P generators rank I J).inv.hom.preserves s

end
end SHIGURE.RealizationFamilies.Marked
