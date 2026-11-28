import Formal.SHIGURE.Part2.Marked.ChartUniversalOverlap
import Formal.SHIGURE.Part2.Marked.MarkedScheme
import Formal.SHIGURE.Part2.Marked.MarkedUniversalGluing

/-! # Injectivity of the actual universal marked realization

An original marked isomorphism transfers selected generating bases. The
actual determinant factorization then compares both points in one chart,
where the original classifier determines the point. Open-cover separation
extends this comparison to the glued representing scheme.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module SchemeDescent
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- An original marked isomorphism transfers the same selected named
columns, since its actual carrier maps preserve the original markings. -/
private theorem hasBasisColumns_of_iso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (I : ChartIndex (sig := sig) generators rank) (e : A ≅ B)
    (hB : hasBasisColumns P generators rank I B) :
    hasBasisColumns P generators rank I A := by
  intro s
  letI := hB s
  letI := schemeMarkedMap_carrier_isIso P generators rank e.hom s
  have square : (selectedGeneratorMap generators rank I s ≫ A.obj.marking s) ≫
      e.hom.hom.realization.hom.onSort s =
        selectedGeneratorMap generators rank I s ≫ B.obj.marking s := by
    rw [Category.assoc, e.hom.hom.preserves s]
  exact IsIso.of_isIso_fac_right square

variable [Finite sig.SortType]

/-- Original isomorphic chart-point marked objects give the same point
in the actual glued scheme. The determinant factorization supplies the
written coordinate overlap used for this comparison. -/
theorem chartPointObjects_gluedPoint_eq_of_iso {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k))
    (I J : ChartIndex (sig := sig) generators rank)
    (f : Over.mk b ⟶ Over.mk (chartBase P generators rank I))
    (g : Over.mk b ⟶ Over.mk (chartBase P generators rank J))
    (e : (chartPointObject P generators rank I T b f).obj ≅
      (chartPointObject P generators rank J T b g).obj) :
    f.left ≫ chartInclusion P generators rank I =
      g.left ≫ chartInclusion P generators rank J := by
  let A := chartPointObject P generators rank I T b f
  let B := chartPointObject P generators rank J T b g
  have hJ : hasBasisColumns P generators rank J A.obj :=
    hasBasisColumns_of_iso P generators rank J e B.property
  obtain ⟨h, hh⟩ := (chartPointObject_hasBasisColumns_iff P generators rank I J T b f).mp hJ
  let p := h ≫ (chartTransition P generators rank I J).hom ≫ (overlapOpen P generators rank J I).ι
  have pbase : p ≫ chartBase P generators rank J = b := by
    calc
      _ = h ≫ (((chartTransition P generators rank I J).hom ≫
          (overlapOpen P generators rank J I).ι) ≫ chartBase P generators rank J) :=
        Category.assoc _ _ _
      _ = h ≫ ((overlapOpen P generators rank I J).ι ≫ chartBase P generators rank I) :=
        congrArg (fun a => h ≫ a) (chartUniversalMarked_overlap_base P generators rank I J)
      _ = f.left ≫ chartBase P generators rank I := by rw [← Category.assoc, hh]
      _ = b := f.w
  let pOver : Over.mk b ⟶ Over.mk (chartBase P generators rank J) := Over.homMk p pbase
  let transition := chartPointObjects_overlapIso P generators rank b I J h f pOver hh rfl
  have equal := schemeSelectedChartOverPoint_eq_of_iso P generators rank J
    (chartPointObject P generators rank J T b pOver).property B.property (transition ≪≫ e)
  have recoverP := congrArg Discrete.as
    (chartClassifierFunctor_chartPointObject P generators rank J T b pOver)
  have recoverG := congrArg Discrete.as
    (chartClassifierFunctor_chartPointObject P generators rank J T b g)
  have points : pOver = g := recoverP.symm.trans (equal.trans recoverG)
  have raw : p = g.left := congrArg (fun a : Over.mk b ⟶
    Over.mk (chartBase P generators rank J) => a.left) points
  calc
    _ = h ≫ (overlapOpen P generators rank I J).ι ≫ chartInclusion P generators rank I := by
      rw [← Category.assoc, hh]
    _ = h ≫ (chartTransition P generators rank I J).hom ≫
        (overlapOpen P generators rank J I).ι ≫ chartInclusion P generators rank J :=
      congrArg (fun a => h ≫ a) ((markedGlueData P generators rank).glue_condition I J).symm
    _ = p ≫ chartInclusion P generators rank J := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun a => a ≫ chartInclusion P generators rank J) raw

/-- Equality of the original universal marked classes determines the
original scheme points wherever both maps have actual chart lifts. -/
private theorem universalMarkedPullback_local_eq {T Y : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k))
    (f g : Over.mk b ⟶ Over.mk (markedSchemeBase P generators rank))
    (equal : relativeMarkPullback P generators rank
        (markClass P generators rank (universalMarked P generators rank)) f =
      relativeMarkPullback P generators rank
        (markClass P generators rank (universalMarked P generators rank)) g)
    (a : Y ⟶ T) (I J : ChartIndex (sig := sig) generators rank)
    (p : Y ⟶ chartScheme P generators rank I) (q : Y ⟶ chartScheme P generators rank J)
    (hp : p ≫ chartInclusion P generators rank I = a ≫ f.left)
    (hq : q ≫ chartInclusion P generators rank J = a ≫ g.left) :
    a ≫ f.left = a ≫ g.left := by
  let c := a ≫ b
  have fbase : f.left ≫ markedSchemeBase P generators rank = b := f.w
  have gbase : g.left ≫ markedSchemeBase P generators rank = b := g.w
  have pbase : p ≫ chartBase P generators rank I = c := by
    rw [← chartInclusion_base P generators rank I, ← Category.assoc, hp, Category.assoc, fbase]
  have qbase : q ≫ chartBase P generators rank J = c := by
    rw [← chartInclusion_base P generators rank J, ← Category.assoc, hq, Category.assoc, gbase]
  let pOver : Over.mk c ⟶ Over.mk (chartBase P generators rank I) := Over.homMk p pbase
  let qOver : Over.mk c ⟶ Over.mk (chartBase P generators rank J) := Over.homMk q qbase
  let aOver : Over.mk c ⟶ Over.mk b := Over.homMk a rfl
  let iI : Over.mk (chartBase P generators rank I) ⟶ Over.mk (markedSchemeBase P generators rank) :=
    Over.homMk (chartInclusion P generators rank I) (chartInclusion_base P generators rank I)
  let iJ : Over.mk (chartBase P generators rank J) ⟶ Over.mk (markedSchemeBase P generators rank) :=
    Over.homMk (chartInclusion P generators rank J) (chartInclusion_base P generators rank J)
  have pcomp : pOver ≫ iI = aOver ≫ f := by
    apply Over.OverMorphism.ext
    exact hp
  have qcomp : qOver ≫ iJ = aOver ≫ g := by
    apply Over.OverMorphism.ext
    exact hq
  let x := markClass P generators rank (universalMarked P generators rank)
  have classes : markClass P generators rank (chartPointObject P generators rank I Y c pOver).obj =
      markClass P generators rank (chartPointObject P generators rank J Y c qOver).obj := by
    calc
      _ = relativeMarkPullback P generators rank x (pOver ≫ iI) :=
        (universalMarked_chartPointClass P generators rank I Y c pOver).symm
      _ = relativeMarkPullback P generators rank x (aOver ≫ f) :=
        congrArg (relativeMarkPullback P generators rank x) pcomp
      _ = markPullback P generators rank a b (relativeMarkPullback P generators rank x f) :=
        relativeMarkPullback_natural P generators rank x a b f
      _ = markPullback P generators rank a b (relativeMarkPullback P generators rank x g) :=
        congrArg (markPullback P generators rank a b) equal
      _ = relativeMarkPullback P generators rank x (aOver ≫ g) :=
        (relativeMarkPullback_natural P generators rank x a b g).symm
      _ = relativeMarkPullback P generators rank x (qOver ≫ iJ) :=
        congrArg (relativeMarkPullback P generators rank x) qcomp.symm
      _ = _ := universalMarked_chartPointClass P generators rank J Y c qOver
  obtain ⟨e⟩ := (markClass_eq_iff P generators rank _ _).mp classes
  exact hp.symm.trans ((chartPointObjects_gluedPoint_eq_of_iso P generators rank c I J
    pOver qOver e).trans hq)

/-- Theorem 6.5: the actual universal marked pullback distinguishes every
pair of relative scheme points on every test scheme. Chartwise detection
uses the original basis determinant overlaps and actual marked isomorphisms. -/
theorem universalMarkedPullback_injective
    (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k)) :
    Function.Injective (fun f : Over.mk b ⟶ Over.mk (markedSchemeBase P generators rank) =>
      relativeMarkPullback P generators rank
        (markClass P generators rank (universalMarked P generators rank)) f) := by
  intro f g equal
  apply Over.OverMorphism.ext
  let C := (markedGlueData P generators rank).openCover
  let F := C.pullback₁ f.left
  apply Scheme.Cover.hom_ext F f.left g.left
  intro I
  let G := C.pullback₁ (F.f I ≫ g.left)
  apply Scheme.Cover.hom_ext G (F.f I ≫ f.left) (F.f I ≫ g.left)
  intro J
  have hp : (G.f J ≫ C.pullbackHom f.left I) ≫ chartInclusion P generators rank I =
      (G.f J ≫ F.f I) ≫ f.left := by
    simpa only [Category.assoc] using
      congrArg (fun z => G.f J ≫ z) (C.pullbackHom_map f.left I)
  have hq : C.pullbackHom (F.f I ≫ g.left) J ≫ chartInclusion P generators rank J =
      (G.f J ≫ F.f I) ≫ g.left :=
    (C.pullbackHom_map (F.f I ≫ g.left) J).trans (Category.assoc _ _ _).symm
  have localEquality := universalMarkedPullback_local_eq P generators rank b f g equal
    (G.f J ≫ F.f I) I J (G.f J ≫ C.pullbackHom f.left I)
      (C.pullbackHom (F.f I ≫ g.left) J) hp hq
  simpa only [Category.assoc] using localEquality

end
end SHIGURE.RealizationFamilies.Marked
