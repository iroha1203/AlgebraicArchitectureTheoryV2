import Formal.SHIGURE.Part2.Marked.AllSchemeChartComparison
import Formal.SHIGURE.Part2.Marked.AffineMarkedComparison
import Formal.SHIGURE.Part2.Marked.AffineMarkedCoefficientPullback
import Formal.SHIGURE.Part2.Marked.MarkedPullbackCoherence
import Formal.SHIGURE.Part2.Marked.MarkedMapGluing
import Formal.SHIGURE.Part2.Marked.AffineMarkedOpenComparison

/-! # Rigidity and actual isomorphisms for marked chart classifiers

Surjective markings onto carriers of a prescribed finite locally free
rank make every original marking-preserving map invertible. The affine
classifier comparisons use the actual sheaf carriers and named sources.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module SchemeDescent
open scoped TensorProduct ChangeOfRings
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- Every original marking-preserving map is an epimorphism on each
carrier, since its composite with the source marking is the target
marking. Equal prescribed ranks then make the actual carrier map invertible. -/
theorem schemeMarkedMap_carrier_isIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (f : A ⟶ B) (s : sig.SortType) : IsIso (f.hom.realization.hom.onSort s) := by
  letI : Epi (B.obj.marking s) := B.property s
  have composite : Epi (A.obj.marking s ≫ f.hom.realization.hom.onSort s) := by
    rw [f.hom.preserves s]
    infer_instance
  letI := composite
  letI : Epi (f.hom.realization.hom.onSort s) := epi_of_epi (A.obj.marking s) _
  exact MinimalScheme.isIso_of_epi_of_finiteLocallyFreeOfRank _
    (A.obj.realization.property.1 s) (B.obj.realization.property.1 s)

/-- The original category of fixed-rank marked realizations already has
only invertible arrows. The inverse is constructed on the actual sheaf
carriers and preserves every original marking. -/
theorem schemeMarkedMap_isIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (f : A ⟶ B) : IsIso f := by
  let eCarrier (s : sig.SortType) : A.obj.realization.obj.carrier s ≅
      B.obj.realization.obj.carrier s := by
    letI := schemeMarkedMap_carrier_isIso P generators rank f s
    exact asIso (f.hom.realization.hom.onSort s)
  let eStructure := SchemeTensorStructure.isoOfCarrierIso eCarrier
    f.hom.realization.hom.preservesTotal f.hom.realization.hom.preservesQuantity
  let eRealization : A.obj.realization ≅ B.obj.realization := ObjectProperty.isoMk _ eStructure
  let inverse : B ⟶ A := ObjectProperty.homMk
    { realization := eRealization.inv
      preserves := fun s => by
        change B.obj.marking s ≫ (eCarrier s).inv = A.obj.marking s
        have forward := f.hom.preserves s
        change A.obj.marking s ≫ (eCarrier s).hom = B.obj.marking s at forward
        rw [← forward, Category.assoc, Iso.hom_inv_id, Category.comp_id] }
  let e : A ≅ B :=
    { hom := f
      inv := inverse
      hom_inv_id := (schemeMarked_hom_subsingleton P generators rank A A).elim _ _
      inv_hom_id := (schemeMarked_hom_subsingleton P generators rank B B).elim _ _ }
  exact e.isIso_hom

/-- The actual marking-preserving morphism supplies its original
isomorphism, with the given morphism retained as the forward arrow. -/
def schemeMarkedIsoOfHom {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (f : A ⟶ B) : A ≅ B := by
  letI := schemeMarkedMap_isIso P generators rank f
  exact asIso f

/-- The canonical isomorphism retains the original marked forward map. -/
theorem schemeMarkedIsoOfHom_hom {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (f : A ⟶ B) : (schemeMarkedIsoOfHom P generators rank f).hom = f := rfl

/-- Equal actual chart classifiers induce equal original quotient-ring
points on each affine open, by their global coefficient maps and actual
structure-sheaf restrictions. -/
theorem schemeSelectedSectionChartPoint_eq_of_chartHom_eq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (I : ChartIndex (sig := sig) generators rank)
    (hA : hasBasisColumns P generators rank I A) (hB : hasBasisColumns P generators rank I B)
    (equal : schemeSelectedChartHom P generators rank A I hA =
      schemeSelectedChartHom P generators rank B I hB) (U : T.affineOpens) :
    letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
    schemeSelectedSectionChartPoint P generators rank A I hA U =
      schemeSelectedSectionChartPoint P generators rank B I hB U := by
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  have equalityGlobal : schemeSelectedChartRingHom P generators rank A I hA =
      schemeSelectedChartRingHom P generators rank B I hB := by
    apply CommRingCat.hom_ext
    have h := congrArg (schemeSpecRingHom (CommRingCat.of (ChartRing rank I P))) equal
    simpa only [schemeSelectedChartHom, schemeSpecRingHom_schemePointOfRingHom] using h
  have equalityLocal := congrArg (fun q => q ≫
    T.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op) equalityGlobal
  dsimp only at equalityLocal
  rw [schemeSelectedChartRingHom_restrict, schemeSelectedChartRingHom_restrict] at equalityLocal
  apply AlgHom.ext
  intro x
  exact ConcreteCategory.congr_hom equalityLocal x

/-- Equal actual classifiers give an isomorphism of the original affine
section realizations which preserves every named marking, on all affine
opens of the arbitrary test scheme. -/
theorem schemeSelectedSections_iso_of_chartHom_eq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (I : ChartIndex (sig := sig) generators rank)
    (hA : hasBasisColumns P generators rank I A) (hB : hasBasisColumns P generators rank I B)
    (equal : schemeSelectedChartHom P generators rank A I hA =
      schemeSelectedChartHom P generators rank B I hB) (U : T.affineOpens) :
    ∃ e : (schemeMarkedAffineSections P generators rank A U).val.realization.obj ≅
        (schemeMarkedAffineSections P generators rank B U).val.realization.obj,
      ∀ s x, e.hom.onSort s ((schemeMarkedAffineSections P generators rank A U).val.marking s x) =
        (schemeMarkedAffineSections P generators rank B U).val.marking s x := by
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  have pointEqual := schemeSelectedSectionChartPoint_eq_of_chartHom_eq
    P generators rank I hA hB equal U
  have comparisonA := schemeSelectedSectionChartPoint_comparison P generators rank A I hA U
  rw [pointEqual] at comparisonA
  obtain ⟨eA, mA⟩ := comparisonA
  obtain ⟨eB, mB⟩ := schemeSelectedSectionChartPoint_comparison P generators rank B I hB U
  refine ⟨eA.symm ≪≫ eB, fun s x => ?_⟩
  change eB.hom.onSort s (eA.inv.onSort s _) = _
  rw [← mA s x]
  change eB.hom.onSort s
    ((tensorStructureIsoOnSort eA s).symm ((tensorStructureIsoOnSort eA s) _)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact mB s x


/-- The canonical spectra of all actual affine opens form an open cover. -/
def actualAffineSpectrumCover (T : Scheme.{u}) : Scheme.OpenCover.{u} T where
  I₀ := T.affineOpens
  X U := Spec Γ(T, U.1)
  f U := U.property.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    have hx : x ∈ (⨆ U : T.affineOpens, (U : T.Opens)) := by
      rw [iSup_affineOpens_eq_top]
      trivial
    obtain ⟨U, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    refine ⟨U, ?_⟩
    rw [U.property.range_fromSpec]
    exact hx

/-- A marking-preserving isomorphism of original affine-open section
structures gives the actual marked isomorphism on their canonical spectra. -/
def schemeMarkedAffineIsoOfSectionsIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (A B : SchemeMarkedRealization P generators rank b)
    (U : T.affineOpens)
    (comparison : ∃ e : (schemeMarkedAffineSections P generators rank A U).val.realization.obj ≅
        (schemeMarkedAffineSections P generators rank B U).val.realization.obj,
      ∀ s x, e.hom.onSort s ((schemeMarkedAffineSections P generators rank A U).val.marking s x) =
        (schemeMarkedAffineSections P generators rank B U).val.marking s x) :
    (schemeMarkedPullback P generators rank U.property.fromSpec b).obj A ≅
      (schemeMarkedPullback P generators rank U.property.fromSpec b).obj B := by
  let C := schemeMarkedAffineSections P generators rank A U
  let D := schemeMarkedAffineSections P generators rank B U
  let e : C.val.realization ≅ D.val.realization :=
    ObjectProperty.isoMk _ (Classical.choose comparison)
  have preserves : ∀ s, (e.hom.hom.onSort s).comp (C.val.marking s) = D.val.marking s := by
    intro s
    apply LinearMap.ext
    exact Classical.choose_spec comparison s
  let onAffine : schemeMarkedOnAffine P generators rank A U ≅
      schemeMarkedOnAffine P generators rank B U :=
    (schemeMarkedAffineRestrictionIso P generators rank A U).symm ≪≫
      affineMarkedToSchemeIso P generators rank C D e preserves ≪≫
        schemeMarkedAffineRestrictionIso P generators rank B U
  exact (schemeMarkedBaseCongr P generators rank (affineFromSpec_base b U)).inverse.mapIso onAffine

/-- Isomorphisms of actual affine section structures preserving their
original markings give one original global marked isomorphism. -/
def schemeMarkedIsoOfAffineSectionsIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (A B : SchemeMarkedRealization P generators rank b)
    (comparison : ∀ U : T.affineOpens,
      ∃ e : (schemeMarkedAffineSections P generators rank A U).val.realization.obj ≅
          (schemeMarkedAffineSections P generators rank B U).val.realization.obj,
        ∀ s x, e.hom.onSort s ((schemeMarkedAffineSections P generators rank A U).val.marking s x) =
          (schemeMarkedAffineSections P generators rank B U).val.marking s x) : A ≅ B :=
  schemeMarkedIso_glue_openCover P generators rank (actualAffineSpectrumCover T) A B
    (fun U => schemeMarkedAffineIsoOfSectionsIso P generators rank A B U (comparison U))

/-- Equal actual classifiers give actual marking-preserving isomorphisms
on the canonical spectra of every original affine open. -/
def schemeMarkedAffineIsoOfChartHomEq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (I : ChartIndex (sig := sig) generators rank)
    (hA : hasBasisColumns P generators rank I A) (hB : hasBasisColumns P generators rank I B)
    (equal : schemeSelectedChartHom P generators rank A I hA =
      schemeSelectedChartHom P generators rank B I hB) (U : T.affineOpens) :
    (schemeMarkedPullback P generators rank U.property.fromSpec b).obj A ≅
      (schemeMarkedPullback P generators rank U.property.fromSpec b).obj B :=
  schemeMarkedAffineIsoOfSectionsIso P generators rank A B U
    (schemeSelectedSections_iso_of_chartHom_eq P generators rank I hA hB equal U)

/-- Equal actual classifiers are the same actual marked object up to its
original isomorphism, by affine comparison and marked map descent. -/
def schemeMarkedIsoOfChartHomEq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (I : ChartIndex (sig := sig) generators rank)
    (hA : hasBasisColumns P generators rank I A) (hB : hasBasisColumns P generators rank I B)
    (equal : schemeSelectedChartHom P generators rank A I hA =
      schemeSelectedChartHom P generators rank B I hB) : A ≅ B :=
  schemeMarkedIsoOfAffineSectionsIso P generators rank A B
    (schemeSelectedSections_iso_of_chartHom_eq P generators rank I hA hB equal)


/-- Every equality between the actual relative chart points lifts to an
original isomorphism in the selected-basis marked groupoid. -/
instance chartClassifierFunctor_full (I : ChartIndex (sig := sig) generators rank)
    (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k)) :
    (chartClassifierFunctor P generators rank I T b).Full where
  map_surjective {A B} m := by
    have points := Discrete.eq_of_hom m
    have equal : schemeSelectedChartHom P generators rank A.of.obj I A.of.property =
        schemeSelectedChartHom P generators rank B.of.obj I B.of.property :=
      congrArg (fun f : Over.mk b ⟶ Over.mk (chartBase P generators rank I) => f.left) points
    let e := schemeMarkedIsoOfChartHomEq P generators rank I A.of.property B.of.property equal
    exact ⟨⟨ObjectProperty.isoMk _ e⟩, Subsingleton.elim _ _⟩


/-- Equality of actual marked classes can be checked on every scheme open
cover: local original marked isomorphisms glue to an original global one. -/
theorem mark_eq_of_openCover {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (cover : Scheme.OpenCover.{u} T)
    (x y : Mark P generators rank b)
    (equal : ∀ i, markPullback P generators rank (cover.f i) b x =
      markPullback P generators rank (cover.f i) b y) : x = y := by
  let qx := (equivShrink
    (Quotient (isIsomorphicSetoid (SchemeMarkedRealization P generators rank b)))).symm x
  let qy := (equivShrink
    (Quotient (isIsomorphicSetoid (SchemeMarkedRealization P generators rank b)))).symm y
  let A := qx.out
  let B := qy.out
  have hx : (equivShrink _).toFun (Quotient.mk _ A) = x := by
    change (equivShrink _).toFun (Quotient.mk _ qx.out) = x
    rw [Quotient.out_eq]
    exact (equivShrink _).apply_symm_apply x
  have hy : (equivShrink _).toFun (Quotient.mk _ B) = y := by
    change (equivShrink _).toFun (Quotient.mk _ qy.out) = y
    rw [Quotient.out_eq]
    exact (equivShrink _).apply_symm_apply y
  let localIso (i : cover.I₀) :
      (schemeMarkedPullback P generators rank (cover.f i) b).obj A ≅
        (schemeMarkedPullback P generators rank (cover.f i) b).obj B := by
    have hi := (markPullback_mk P generators rank (cover.f i) b A).symm.trans
      ((congrArg (markPullback P generators rank (cover.f i) b) hx).trans
        ((equal i).trans
          ((congrArg (markPullback P generators rank (cover.f i) b) hy.symm).trans
            (markPullback_mk P generators rank (cover.f i) b B))))
    exact (Quotient.exact ((equivShrink _).injective hi)).some
  have classEqual : Quotient.mk (isIsomorphicSetoid (SchemeMarkedRealization P generators rank b)) A =
      Quotient.mk _ B :=
    Quotient.sound ⟨schemeMarkedIso_glue_openCover P generators rank cover A B localIso⟩
  exact hx.symm.trans ((congrArg (equivShrink _).toFun classEqual).trans hy)

end
end SHIGURE.RealizationFamilies.Marked
