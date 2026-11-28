import Formal.SHIGURE.Part2.Marked.MarkedChartFullFaithfulness
import Formal.SHIGURE.Part2.Marked.RelativeMarkPullback
import Mathlib.AlgebraicGeometry.Gluing

/-! # From local marked points to global points

Injectivity of actual universal-class pullback supplies the compatibility
needed to glue locally representing scheme morphisms. Equality of marked
classes is reflected by the original marked isomorphisms on an open cover.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- An actual universal marked class represents all marked classes once
its pullback is injective and locally surjective on every test scheme. -/
theorem relativeMarkPullback_surjective_of_local {X : Scheme.{u}}
    (b : X ⟶ Spec (CommRingCat.of k)) (x : Mark P generators rank b)
    (injective : ∀ (T : Scheme.{u}) (c : T ⟶ Spec (CommRingCat.of k)),
      Function.Injective (fun f : Over.mk c ⟶ Over.mk b => relativeMarkPullback P generators rank x f))
    (locally : ∀ (T : Scheme.{u}) (c : T ⟶ Spec (CommRingCat.of k))
      (y : Mark P generators rank c), ∃ cover : Scheme.OpenCover.{u} T,
        ∀ i, ∃ f : Over.mk (cover.f i ≫ c) ⟶ Over.mk b,
          relativeMarkPullback P generators rank x f = markPullback P generators rank (cover.f i) c y)
    (T : Scheme.{u}) (c : T ⟶ Spec (CommRingCat.of k)) :
    Function.Surjective (fun f : Over.mk c ⟶ Over.mk b => relativeMarkPullback P generators rank x f) := by
  classical
  intro y
  obtain ⟨cover, localPoints⟩ := locally T c y
  choose points points_eq using localPoints
  let inclusion (i : cover.I₀) : Over.mk (cover.f i ≫ c) ⟶ Over.mk c := Over.homMk (cover.f i) rfl
  have compatible (i j : cover.I₀) :
      pullback.fst (cover.f i) (cover.f j) ≫ (points i).left =
        pullback.snd (cover.f i) (cover.f j) ≫ (points j).left := by
    let W := pullback (cover.f i) (cover.f j)
    let p : W ⟶ cover.X i := pullback.fst _ _
    let q : W ⟶ cover.X j := pullback.snd _ _
    let d := p ≫ (cover.f i ≫ c)
    let pi : Over.mk d ⟶ Over.mk (cover.f i ≫ c) := Over.homMk p rfl
    let pj : Over.mk d ⟶ Over.mk (cover.f j ≫ c) := Over.homMk q
      ((Category.assoc q (cover.f j) c).symm.trans
        ((congrArg (fun h => h ≫ c) (pullback.condition (f := cover.f i) (g := cover.f j)).symm).trans
          (Category.assoc p (cover.f i) c)))
    have square : pi ≫ inclusion i = pj ≫ inclusion j := by
      apply Over.OverMorphism.ext
      exact pullback.condition (f := cover.f i) (g := cover.f j)
    have values : relativeMarkPullback P generators rank x (pi ≫ points i) =
        relativeMarkPullback P generators rank x (pj ≫ points j) := by
      calc
        _ = relativeMarkPullback P generators rank
            (relativeMarkPullback P generators rank x (points i)) pi :=
          relativeMarkPullback_comp P generators rank x pi (points i)
        _ = relativeMarkPullback P generators rank
            (relativeMarkPullback P generators rank y (inclusion i)) pi :=
          congrArg (fun z => relativeMarkPullback P generators rank z pi) (points_eq i)
        _ = relativeMarkPullback P generators rank y (pi ≫ inclusion i) :=
          (relativeMarkPullback_comp P generators rank y pi (inclusion i)).symm
        _ = relativeMarkPullback P generators rank y (pj ≫ inclusion j) :=
          congrArg (relativeMarkPullback P generators rank y) square
        _ = relativeMarkPullback P generators rank
            (relativeMarkPullback P generators rank y (inclusion j)) pj :=
          relativeMarkPullback_comp P generators rank y pj (inclusion j)
        _ = relativeMarkPullback P generators rank
            (relativeMarkPullback P generators rank x (points j)) pj :=
          congrArg (fun z => relativeMarkPullback P generators rank z pj) (points_eq j).symm
        _ = relativeMarkPullback P generators rank x (pj ≫ points j) :=
          (relativeMarkPullback_comp P generators rank x pj (points j)).symm
    exact congrArg (fun f : Over.mk d ⟶ Over.mk b => f.left) (injective W d values)
  let g : T ⟶ X := cover.glueMorphisms (fun i => (points i).left) compatible
  have base : g ≫ b = c := by
    apply cover.hom_ext (g ≫ b) c
    intro i
    change cover.f i ≫ (cover.glueMorphisms (fun j => (points j).left) compatible ≫ b) = _
    rw [← Category.assoc, cover.ι_glueMorphisms]
    exact Over.w (points i)
  let f : Over.mk c ⟶ Over.mk b := Over.homMk g base
  refine ⟨f, mark_eq_of_openCover P generators rank c cover _ y (fun i => ?_)⟩
  have restrict : inclusion i ≫ f = points i := by
    apply Over.OverMorphism.ext
    exact cover.ι_glueMorphisms _ compatible i
  calc
    _ = relativeMarkPullback P generators rank
        (relativeMarkPullback P generators rank x f) (inclusion i) := rfl
    _ = relativeMarkPullback P generators rank x (inclusion i ≫ f) :=
      (relativeMarkPullback_comp P generators rank x (inclusion i) f).symm
    _ = relativeMarkPullback P generators rank x (points i) :=
      congrArg (relativeMarkPullback P generators rank x) restrict
    _ = _ := points_eq i
end
end SHIGURE.RealizationFamilies.Marked
