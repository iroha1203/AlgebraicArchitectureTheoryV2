import Formal.SHIGURE.Part2.Marked.RelativeMarkPullback
import Formal.SHIGURE.Part2.Marked.MarkedGluingData
import Formal.SHIGURE.Part2.Marked.ChartUniversalOverlap
import Formal.SHIGURE.Part2.Marked.MarkedScheme

/-! # The actual universal marked realization on the glued scheme

The chart universal objects are glued by their actual marking-preserving
coordinate transitions. The native marked descent constructor supplies
actual global sheaves and operations, and recovers each original chart.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- The small Mark set receives the actual isomorphism class of a marked object. -/
def markClass {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) : Mark P generators rank b :=
  (equivShrink _).toFun (Quotient.mk _ A)

omit [Finite sig.SortType] in
/-- Equality of the small marked classes is precisely an isomorphism
of the original marked realizations with their actual sheaf carriers. -/
theorem markClass_eq_iff {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A B : SchemeMarkedRealization P generators rank b) :
    markClass P generators rank A = markClass P generators rank B ↔ Nonempty (A ≅ B) := by
  constructor
  · intro h
    exact Quotient.exact ((equivShrink _).injective h)
  · intro h
    exact congrArg (equivShrink _).toFun (Quotient.sound h)

omit [Finite sig.SortType] in
/-- Every small marked class has a representative among the original
marked sheaf realizations. -/
theorem markClass_surjective (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k)) :
    Function.Surjective (markClass P generators rank (b := b)) := by
  intro x
  let q := (equivShrink
    (Quotient (isIsomorphicSetoid (SchemeMarkedRealization P generators rank b)))).symm x
  refine ⟨q.out, ?_⟩
  change (equivShrink _).toFun (Quotient.mk _ q.out) = x
  rw [Quotient.out_eq]
  exact (equivShrink _).apply_symm_apply x

omit [Finite sig.SortType] in
/-- The action on small marked classes is induced by the actual marked
sheaf pullback functor, on every original representative. -/
theorem markClass_pullback {T Y : Scheme.{u}} (f : Y ⟶ T)
    (b : T ⟶ Spec (CommRingCat.of k)) (A : SchemeMarkedRealization P generators rank b) :
    markPullback P generators rank f b (markClass P generators rank A) =
      markClass P generators rank ((schemeMarkedPullback P generators rank f b).obj A) := by
  let F := schemeMarkedPullback P generators rank f b
  let qmap : Quotient (isIsomorphicSetoid (SchemeMarkedRealization P generators rank b)) →
      Quotient (isIsomorphicSetoid (SchemeMarkedRealization P generators rank (f ≫ b))) :=
    Quotient.map F.obj (fun _ _ h => ⟨F.mapIso h.some⟩)
  exact congrArg (fun q => (equivShrink _).toFun (qmap q))
    ((equivShrink _).left_inv (Quotient.mk _ A))

omit [Finite sig.SortType] in
/-- Relative pullback of an original marked class is the class of its
actual sheaf pullback with precisely the relative base-map transport. -/
theorem relativeMarkPullback_markClass {X T : Scheme.{u}}
    {b : X ⟶ Spec (CommRingCat.of k)} {c : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) (f : Over.mk c ⟶ Over.mk b) :
    relativeMarkPullback P generators rank (markClass P generators rank A) f =
      markClass P generators rank
        ((schemeMarkedBaseCongrFunctor P generators rank (Over.w f)).obj
          ((schemeMarkedPullback P generators rank f.left b).obj A)) :=
  (congrArg (markBaseCongr P generators rank (Over.w f))
    (markClass_pullback P generators rank f.left b A)).trans
      (markBaseCongr_mk P generators rank (Over.w f)
        ((schemeMarkedPullback P generators rank f.left b).obj A))

/-- Reindex a chart comparison along the identifications of its two marked objects. -/
private def isoAtObjects {C : Type*} [Category C] (A B : C) {A' B' : C}
    (e : A' ≅ B') (hA : A = A') (hB : B = B') : A ≅ B :=
  hA ▸ hB ▸ e

omit [Finite sig.SortType] in
/-- Restriction to a common test carries the same marked object as pullback along the chart point. -/
private theorem markedCommonPullback_eq_chart_pullback {X U T : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k))
    (f : U ⟶ X) (c : U ⟶ Spec (CommRingCat.of k)) (hc : c = f ≫ b)
    (A : SchemeMarkedRealization P generators rank c) (q : T ⟶ X) (p : T ⟶ U) (hp : p ≫ f = q)
    (w : p ≫ c = q ≫ b) :
    markedCommonPullback P generators rank b f ((schemeMarkedBaseCongrFunctor P generators rank hc).obj A) q p hp =
      (schemeMarkedBaseCongrFunctor P generators rank w).obj ((schemeMarkedPullback P generators rank p c).obj A) := by
  subst c
  rfl

/-- The original universal chart objects with their actual overlap
isomorphisms form genuine marked gluing data on the glued scheme. -/
def universalMarkedLocalData :
    MarkedOpenLocalGluingData P generators rank (markedGlueData P generators rank).openCover
      (markedSchemeBase P generators rank) where
  obj I := (schemeMarkedBaseCongrFunctor P generators rank
    (chartInclusion_base P generators rank I).symm).obj
      (chartUniversalMarked P generators rank I)
  iso {T} q {I J} p r hp hr := by
    let geometry := markedGlueData P generators rank
    let common := hp.trans hr.symm
    let overlap : T ⟶ chartOverlap P generators rank I J :=
      PullbackCone.IsLimit.lift (geometry.vPullbackConeIsLimit I J) p r common
    have hI : overlap ≫ (overlapOpen P generators rank I J).ι = p :=
      PullbackCone.IsLimit.lift_fst (geometry.vPullbackConeIsLimit I J) p r common
    have hJ : overlap ≫ ((chartTransition P generators rank I J).hom ≫
        (overlapOpen P generators rank J I).ι) = r :=
      PullbackCone.IsLimit.lift_snd (geometry.vPullbackConeIsLimit I J) p r common
    let b := q ≫ markedSchemeBase P generators rank
    have baseI : p ≫ chartBase P generators rank I = b :=
      (congrArg (fun a => p ≫ a) (chartInclusion_base P generators rank I).symm).trans
        (markedCommonBase (markedSchemeBase P generators rank) (chartInclusion P generators rank I) q p hp)
    have baseJ : r ≫ chartBase P generators rank J = b :=
      (congrArg (fun a => r ≫ a) (chartInclusion_base P generators rank J).symm).trans
        (markedCommonBase (markedSchemeBase P generators rank) (chartInclusion P generators rank J) q r hr)
    let fI : Over.mk b ⟶ Over.mk (chartBase P generators rank I) := Over.homMk p baseI
    let fJ : Over.mk b ⟶ Over.mk (chartBase P generators rank J) := Over.homMk r baseJ
    exact isoAtObjects _ _ (chartPointObjects_overlapIso P generators rank b I J overlap fI fJ hI hJ).symm
      (markedCommonPullback_eq_chart_pullback P generators rank _ _ _ (chartInclusion_base P generators rank I).symm
        (chartUniversalMarked P generators rank I) q p hp baseI)
      (markedCommonPullback_eq_chart_pullback P generators rank _ _ _ (chartInclusion_base P generators rank J).symm
        (chartUniversalMarked P generators rank J) q r hr baseJ)

/-- The glued universal realization retains the surjective sheaf markings
and the original multilinear operations satisfying all required Laws. -/
def universalMarked :
    SchemeMarkedRealization P generators rank (markedSchemeBase P generators rank) :=
  markedOpenGluingObject P generators rank (markedGlueData P generators rank).openCover
    (universalMarkedLocalData P generators rank)

/-- The actual universal marked realization restricts to the original
normalized universal marked object on each original quotient chart. -/
def universalMarked_chartIso (I : ChartIndex (sig := sig) generators rank) :
    (schemeMarkedBaseCongrFunctor P generators rank (chartInclusion_base P generators rank I)).obj
      ((schemeMarkedPullback P generators rank (chartInclusion P generators rank I)
        (markedSchemeBase P generators rank)).obj (universalMarked P generators rank)) ≅
      chartUniversalMarked P generators rank I :=
  (schemeMarkedBaseCongrFunctor P generators rank (chartInclusion_base P generators rank I)).mapIso
    (markedOpenGluingObject_iso P generators rank (markedGlueData P generators rank).openCover
      (universalMarkedLocalData P generators rank) I)

/-- Universal-class pullback on each actual chart is the original
normalized universal marked chart class. -/
theorem universalMarked_chartClass (I : ChartIndex (sig := sig) generators rank) :
    relativeMarkPullback P generators rank
      (markClass P generators rank (universalMarked P generators rank))
      (Over.homMk (chartInclusion P generators rank I) (chartInclusion_base P generators rank I)) =
        markClass P generators rank (chartUniversalMarked P generators rank I) := by
  refine (relativeMarkPullback_markClass P generators rank
    (universalMarked P generators rank)
      (Over.homMk (chartInclusion P generators rank I) (chartInclusion_base P generators rank I))).trans ?_
  exact (markClass_eq_iff P generators rank _ _).mpr ⟨universalMarked_chartIso P generators rank I⟩

/-- Pulling the actual universal marked class along an original chart
point recovers its original actual marked chart-point object. -/
theorem universalMarked_chartPointClass (I : ChartIndex (sig := sig) generators rank)
    (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k))
    (f : Over.mk b ⟶ Over.mk (chartBase P generators rank I)) :
    relativeMarkPullback P generators rank
      (markClass P generators rank (universalMarked P generators rank))
      (f ≫ Over.homMk (chartInclusion P generators rank I) (chartInclusion_base P generators rank I)) =
        markClass P generators rank (chartPointObject P generators rank I T b f).obj := by
  calc
    _ = relativeMarkPullback P generators rank
        (relativeMarkPullback P generators rank
          (markClass P generators rank (universalMarked P generators rank))
            (Over.homMk (chartInclusion P generators rank I) (chartInclusion_base P generators rank I))) f :=
      relativeMarkPullback_comp P generators rank
        (markClass P generators rank (universalMarked P generators rank)) f _
    _ = relativeMarkPullback P generators rank
        (markClass P generators rank (chartUniversalMarked P generators rank I)) f :=
      congrArg (fun x => relativeMarkPullback P generators rank x f)
        (universalMarked_chartClass P generators rank I)
    _ = _ := relativeMarkPullback_markClass P generators rank (chartUniversalMarked P generators rank I) f

end
end SHIGURE.RealizationFamilies.Marked
