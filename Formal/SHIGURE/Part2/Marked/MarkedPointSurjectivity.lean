import Formal.SHIGURE.Part2.Marked.MarkedPointInjectivity
import Formal.SHIGURE.Part2.Marked.MarkedUniversalGluing
import Formal.SHIGURE.Part2.Marked.MarkedPointLocalToGlobal

/-! # Surjectivity of actual marked-scheme points

The original basis-column opens cover every actual marked realization.
On each such open its actual chart classifier supplies a relative point,
and the universal marked class recovers the original local class.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory SchemeDescent
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- The original selected-basis loci form an actual scheme open cover. -/
def markedBasisOpenCover {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) : Scheme.OpenCover.{u} T :=
  T.openCoverOfIsOpenCover (basisColumnsOpen P generators rank A)
    (basisColumnsOpen_cover P generators rank A)

/-- The indicated original columns are an actual global sheaf basis on
the corresponding component of the basis-column cover. -/
theorem markedBasisOpenCover_hasBasis {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) (I : ChartIndex (sig := sig) generators rank) :
    hasBasisColumns P generators rank I
      ((schemeMarkedPullback P generators rank ((markedBasisOpenCover P generators rank A).f I) b).obj A) := by
  change hasBasisColumns P generators rank I
    ((schemeMarkedPullback P generators rank (basisColumnsOpen P generators rank A I).ι b).obj A)
  exact (basisColumnsOpen_iff P generators rank A I _).mp ⟨𝟙 _, Category.id_comp _⟩

omit [Finite sig.SortType] in
/-- The original actual based chart classifier is inverted on marked
classes by the original universal marked chart-point object. -/
theorem chartPointObject_classify_markClass (I : ChartIndex (sig := sig) generators rank)
    {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) (h : hasBasisColumns P generators rank I A) :
    markClass P generators rank
      (chartPointObject P generators rank I T b
        (schemeSelectedChartOverPoint P generators rank A I h)).obj = markClass P generators rank A := by
  let f := schemeSelectedChartOverPoint P generators rank A I h
  let B := chartPointObject P generators rank I T b f
  have points : schemeSelectedChartOverPoint P generators rank B.obj I B.property = f :=
    congrArg Discrete.as (chartClassifierFunctor_chartPointObject P generators rank I T b f)
  have classifier : schemeSelectedChartHom P generators rank B.obj I B.property =
      schemeSelectedChartHom P generators rank A I h :=
    congrArg (fun q : Over.mk b ⟶ Over.mk (chartBase P generators rank I) => q.left) points
  exact (markClass_eq_iff P generators rank B.obj A).mpr
    ⟨schemeMarkedIsoOfChartHomEq P generators rank I B.property h classifier⟩

/-- Every original marked class is locally the actual pullback of the
actual glued universal marked class, on its own selected-basis open cover. -/
theorem universalMarkedPullback_locallySurjective (T : Scheme.{u})
    (b : T ⟶ Spec (CommRingCat.of k)) (y : Mark P generators rank b) :
    ∃ cover : Scheme.OpenCover.{u} T,
      ∀ i, ∃ f : Over.mk (cover.f i ≫ b) ⟶ Over.mk (markedSchemeBase P generators rank),
        relativeMarkPullback P generators rank
          (markClass P generators rank (universalMarked P generators rank)) f =
            markPullback P generators rank (cover.f i) b y := by
  obtain ⟨A, rfl⟩ := markClass_surjective P generators rank T b y
  let cover := markedBasisOpenCover P generators rank A
  refine ⟨cover, fun I => ?_⟩
  let B := (schemeMarkedPullback P generators rank (cover.f I) b).obj A
  have basis : hasBasisColumns P generators rank I B := markedBasisOpenCover_hasBasis P generators rank A I
  let f := schemeSelectedChartOverPoint P generators rank B I basis
  let inclusion : Over.mk (chartBase P generators rank I) ⟶ Over.mk (markedSchemeBase P generators rank) :=
    Over.homMk (chartInclusion P generators rank I) (chartInclusion_base P generators rank I)
  refine ⟨f ≫ inclusion, ?_⟩
  exact (universalMarked_chartPointClass P generators rank I (cover.X I) (cover.f I ≫ b) f).trans
    ((chartPointObject_classify_markClass P generators rank I B basis).trans
      (markClass_pullback P generators rank (cover.f I) b A).symm)

/-- Every original marked class on every test scheme is the actual
pullback class of the actual glued universal marked realization. -/
theorem universalMarkedPullback_surjective (T : Scheme.{u})
    (b : T ⟶ Spec (CommRingCat.of k)) :
    Function.Surjective (fun f : Over.mk b ⟶ Over.mk (markedSchemeBase P generators rank) =>
      relativeMarkPullback P generators rank
        (markClass P generators rank (universalMarked P generators rank)) f) :=
  relativeMarkPullback_surjective_of_local P generators rank (markedSchemeBase P generators rank)
    (markClass P generators rank (universalMarked P generators rank))
    (fun T b => universalMarkedPullback_injective P generators rank T b)
    (universalMarkedPullback_locallySurjective P generators rank) T b

/-- The original actual universal marked class represents the original
marked classes on every test scheme. -/
theorem universalMarkedPullback_bijective (T : Scheme.{u})
    (b : T ⟶ Spec (CommRingCat.of k)) :
    Function.Bijective (fun f : Over.mk b ⟶ Over.mk (markedSchemeBase P generators rank) =>
      relativeMarkPullback P generators rank
        (markClass P generators rank (universalMarked P generators rank)) f) :=
  ⟨universalMarkedPullback_injective P generators rank T b,
    universalMarkedPullback_surjective P generators rank T b⟩

end
end SHIGURE.RealizationFamilies.Marked
