import Formal.SHIGURE.Part2.Marked.MarkedPullbackCoherence

/-! # Marked classes on the relative category of test schemes

The actual marked pullback and its canonical base-map transports give an
ordinary contravariant action on relative scheme morphisms. The action
retains the original marked class heterogeneously before base transport.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- Pull back an original marked class along a relative test-scheme map,
using its written structure-map equality to identify the actual base. -/
def relativeMarkPullback {X T : Scheme.{u}}
    {b : X ⟶ Spec (CommRingCat.of k)} {c : T ⟶ Spec (CommRingCat.of k)}
    (x : Mark P generators rank b) (f : Over.mk c ⟶ Over.mk b) :
    Mark P generators rank c :=
  markBaseCongr P generators rank (Over.w f) (markPullback P generators rank f.left b x)

/-- Relative pullback retains the actual pullback class before the
canonical identification of its structure map. -/
theorem relativeMarkPullback_heq {X T : Scheme.{u}}
    {b : X ⟶ Spec (CommRingCat.of k)} {c : T ⟶ Spec (CommRingCat.of k)}
    (x : Mark P generators rank b) (f : Over.mk c ⟶ Over.mk b) :
    HEq (relativeMarkPullback P generators rank x f)
      (markPullback P generators rank f.left b x) :=
  markBaseCongr_heq P generators rank (Over.w f) _

/-- The relative identity acts by the original identity marked class. -/
theorem relativeMarkPullback_id {X : Scheme.{u}}
    (b : X ⟶ Spec (CommRingCat.of k)) (x : Mark P generators rank b) :
    relativeMarkPullback P generators rank x (𝟙 (Over.mk b)) = x :=
  markPullback_id P generators rank b x

/-- Relative marked pullback respects composition of actual relative
scheme maps, including all of their structure-map equalities. -/
theorem relativeMarkPullback_comp {X T Z : Scheme.{u}}
    {b : X ⟶ Spec (CommRingCat.of k)} {c : T ⟶ Spec (CommRingCat.of k)}
    {d : Z ⟶ Spec (CommRingCat.of k)}
    (x : Mark P generators rank b)
    (f : Over.mk d ⟶ Over.mk c) (g : Over.mk c ⟶ Over.mk b) :
    relativeMarkPullback P generators rank x (f ≫ g) =
      relativeMarkPullback P generators rank (relativeMarkPullback P generators rank x g) f := by
  let inner := markPullback P generators rank g.left b x
  let nested := markPullback P generators rank f.left (g.left ≫ b) inner
  have composition := markPullback_comp P generators rank g.left f.left b x
  have base := markPullback_baseCongr P generators rank f.left
    (b := g.left ≫ b) (c := c) (Over.w g) inner
  change markBaseCongr P generators rank (Over.w (f ≫ g))
      (markPullback P generators rank (f.left ≫ g.left) b x) =
    markBaseCongr P generators rank (Over.w f)
      (markPullback P generators rank f.left c
        (markBaseCongr P generators rank (Over.w g) inner))
  calc
    _ = markBaseCongr P generators rank (Over.w (f ≫ g))
        (markBaseCongr P generators rank (Category.assoc f.left g.left b).symm nested) :=
      congrArg (markBaseCongr P generators rank (Over.w (f ≫ g))) composition.symm
    _ = markBaseCongr P generators rank
        ((Category.assoc f.left g.left b).symm.trans (Over.w (f ≫ g))) nested :=
      markBaseCongr_trans P generators rank _ _ nested
    _ = markBaseCongr P generators rank (Over.w f)
        (markBaseCongr P generators rank (congrArg (fun z => f.left ≫ z) (Over.w g)) nested) :=
      (markBaseCongr_trans P generators rank _ _ nested).symm
    _ = _ := congrArg (markBaseCongr P generators rank (Over.w f)) base.symm

/-- The universal-class pullback commutes with every test-scheme map. -/
theorem relativeMarkPullback_natural {X T T' : Scheme.{u}}
    {b : X ⟶ Spec (CommRingCat.of k)}
    (x : Mark P generators rank b) (a : T' ⟶ T)
    (c : T ⟶ Spec (CommRingCat.of k)) (f : Over.mk c ⟶ Over.mk b) :
    relativeMarkPullback P generators rank x
        ((Over.homMk a rfl : Over.mk (a ≫ c) ⟶ Over.mk c) ≫ f) =
      markPullback P generators rank a c (relativeMarkPullback P generators rank x f) := by
  rw [relativeMarkPullback_comp]
  rfl

end
end SHIGURE.RealizationFamilies.Marked
