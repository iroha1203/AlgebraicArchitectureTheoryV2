import Formal.SHIGURE.Part2.Quotient.FrameNativeActions
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp_
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Stabilizers of points of right scheme actions

Section 6.4 uses the equalizer of the orbit map and the constant map.

## Implementation notes

The equalizer is formed in the slice over the point's base. Its group
structure is transported from the subgroup of actual group-valued test
points. This retains arbitrary test schemes and avoids choosing affine
coordinates or expanding group-object diagrams on a concrete equalizer.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u

/-- The native action unit diagram evaluated on any test point. -/
theorem RightSchemeAction.point_one {S : Scheme.{u}} {G : Grp (Over S)}
    {X A : Over S} (a : RightSchemeAction G X) (x : A ⟶ X) :
    lift x (1 : A ⟶ G.X) ≫ a.action = x := by
  have hu : (𝟙 X ⊗ₘ MonObj.one) ≫ a.action = (ρ_ X).hom := by
    apply (cancel_epi (ρ_ X).inv).mp
    simpa only [Category.assoc, Iso.inv_hom_id] using a.unit
  change lift x (toUnit A ≫ MonObj.one) ≫ a.action = x
  rw [← Category.comp_id x, ← lift_map_assoc, hu,
    rightUnitor_hom, lift_fst, Category.comp_id]

/-- The native action associativity diagram evaluated on test points. -/
theorem RightSchemeAction.point_mul {S : Scheme.{u}} {G : Grp (Over S)}
    {X A : Over S} (a : RightSchemeAction G X) (x : A ⟶ X) (g h : A ⟶ G.X) :
    lift x (g * h) ≫ a.action = lift (lift x g ≫ a.action) h ≫ a.action := by
  have e := congrArg (fun t => lift (lift x g) h ≫ t) a.assoc
  simpa only [Hom.mul_def, ← Category.assoc,
    lift_lift_associator_hom, id_tensorHom, tensorHom_id,
    lift_whiskerLeft, lift_whiskerRight] using e

variable {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
variable (action : RightSchemeAction G X) (b : T ⟶ S) (x : Over.mk b ⟶ X)

/-- Pulling the selected point to an arbitrary test object over its base. -/
def stabilizerTestPoint (A : Over T) : (Over.map b).obj A ⟶ X :=
  Over.homMk A.hom rfl ≫ x

/-- Test-point restriction commutes with the selected point. -/
theorem stabilizerTestPoint_natural {A B : Over T} (f : A ⟶ B) :
    (Over.map b).map f ≫ stabilizerTestPoint b x B = stabilizerTestPoint b x A := by
  apply Over.OverMorphism.ext
  simpa only [Over.comp_left, Over.homMk_left, Over.map_map_left, Category.assoc] using
    congrArg (fun t => t ≫ x.left) f.w

/-- The subgroup of original group points fixing the selected point. -/
def stabilizerPointSubgroup (A : Over T) : Subgroup ((Over.map b).obj A ⟶ G.X) where
  carrier := {g | lift (stabilizerTestPoint b x A) g ≫ action.action = stabilizerTestPoint b x A}
  one_mem' := action.point_one _
  mul_mem' := by
    intro g h hg hh
    change lift _ (g * h) ≫ action.action = _
    rw [action.point_mul, hg]
    exact hh
  inv_mem' := by
    intro g hg
    have h := action.point_mul (stabilizerTestPoint b x A) g g⁻¹
    rw [mul_inv_cancel, action.point_one, hg] at h
    exact h.symm

/-- Restriction of stabilizer points along a test morphism. -/
def stabilizerPointMap {A B : Over T} (f : A ⟶ B) :
    stabilizerPointSubgroup action b x B →* stabilizerPointSubgroup action b x A where
  toFun g := ⟨(Over.map b).map f ≫ g.val, by
    have h := congrArg (fun t => (Over.map b).map f ≫ t) g.property
    change (Over.map b).map f ≫ (lift _ g.val ≫ action.action) = _ at h
    rw [← Category.assoc, comp_lift] at h
    simpa only [stabilizerTestPoint_natural] using h⟩
  map_one' := Subtype.ext (MonObj.comp_one _)
  map_mul' g h := Subtype.ext (MonObj.comp_mul _ _ _)

/-- The full group-valued stabilizer functor on the slice of test schemes. -/
def genericStabilizerFunctor : (Over T)ᵒᵖ ⥤ GrpCat where
  obj A := GrpCat.of (stabilizerPointSubgroup action b x A.unop)
  map f := GrpCat.ofHom (stabilizerPointMap action b x f.unop)
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    change (Over.map b).map (𝟙 A.unop) ≫ g.val = g.val
    rw [(Over.map b).map_id, Category.id_comp]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro h
    apply Subtype.ext
    change (Over.map b).map (g.unop ≫ f.unop) ≫ h.val =
      (Over.map b).map g.unop ≫ ((Over.map b).map f.unop ≫ h.val)
    rw [Functor.map_comp, Category.assoc]

/-- The orbit map of the selected point on the base-changed group. -/
def stabilizerOrbit : (groupBaseChange G b).X ⟶ schemeOverBaseChange X b :=
  (schemeOverBaseChangePoints X b _).symm
    (lift (stabilizerTestPoint b x _) (schemeOverBaseChangePoints G.X b _ (𝟙 _)) ≫ action.action)

/-- The constant map whose value is the selected point. -/
def stabilizerConstant : (groupBaseChange G b).X ⟶ schemeOverBaseChange X b :=
  (schemeOverBaseChangePoints X b _).symm (stabilizerTestPoint b x _)

/-- The actual scheme-theoretic equalizer defining the stabilizer. -/
def genericStabilizerScheme : Over T := equalizer (stabilizerOrbit action b x)
  (stabilizerConstant (G := G) b x)

/-- The orbit map evaluates to the original right action on every test scheme. -/
theorem stabilizerOrbit_points (A : Over T) (g : A ⟶ (groupBaseChange G b).X) :
    schemeOverBaseChangePoints X b A (g ≫ stabilizerOrbit action b x) =
      lift (stabilizerTestPoint b x A) (schemeOverBaseChangePoints G.X b A g) ≫ action.action := by
  rw [schemeOverBaseChangePoints_natural]
  simp only [stabilizerOrbit, Equiv.apply_symm_apply, ← Category.assoc, comp_lift,
    stabilizerTestPoint_natural]
  rw [← schemeOverBaseChangePoints_natural, Category.comp_id]

/-- The constant map evaluates to the selected point on every test scheme. -/
theorem stabilizerConstant_points (A : Over T) (g : A ⟶ (groupBaseChange G b).X) :
    schemeOverBaseChangePoints X b A (g ≫ stabilizerConstant (G := G) b x) =
      stabilizerTestPoint b x A := by
  rw [schemeOverBaseChangePoints_natural]
  simp only [stabilizerConstant, Equiv.apply_symm_apply, stabilizerTestPoint_natural]

/-- All test morphisms into the equalizer are exactly the fixing group elements. -/
def genericStabilizerSchemePoints (A : Over T) :
    (A ⟶ genericStabilizerScheme action b x) ≃ stabilizerPointSubgroup action b x A where
  toFun q := ⟨schemeOverBaseChangePoints G.X b A (q ≫ equalizer.ι _ _), by
    have h := congrArg (fun t => schemeOverBaseChangePoints X b A (q ≫ t))
      (equalizer.condition (stabilizerOrbit action b x) (stabilizerConstant (G := G) b x))
    simpa only [← Category.assoc, stabilizerOrbit_points, stabilizerConstant_points] using h⟩
  invFun g := equalizer.lift ((schemeOverBaseChangePoints G.X b A).symm g.val) (by
    apply (schemeOverBaseChangePoints X b A).injective
    rw [stabilizerOrbit_points, stabilizerConstant_points, Equiv.apply_symm_apply]
    exact g.property)
  left_inv q := by
    apply equalizer.hom_ext
    simp only [equalizer.lift_ι, Equiv.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    simp only [equalizer.lift_ι, Equiv.apply_symm_apply]

/-- The equalizer point correspondence commutes with all test morphisms. -/
theorem genericStabilizerSchemePoints_natural {A B : Over T} (f : A ⟶ B)
    (q : B ⟶ genericStabilizerScheme action b x) :
    genericStabilizerSchemePoints action b x A (f ≫ q) =
      stabilizerPointMap action b x f (genericStabilizerSchemePoints action b x B q) := by
  apply Subtype.ext
  exact (schemeOverBaseChangePoints_natural G.X b f (q ≫ equalizer.ι _ _)).trans
    (by rfl)

/-- The actual equalizer represents the group-valued fixing functor. -/
def genericStabilizerRepresentation :
    (genericStabilizerFunctor action b x ⋙ forget _).RepresentableBy
      (genericStabilizerScheme action b x) where
  homEquiv := genericStabilizerSchemePoints action b x _
  homEquiv_comp f q := genericStabilizerSchemePoints_natural action b x f q

/-- The scheme-theoretic stabilizer equipped with its represented group laws. -/
def genericStabilizerGroup : Grp (Over T) := by
  letI := GrpObj.ofRepresentableBy (genericStabilizerScheme action b x)
    (genericStabilizerFunctor action b x) (genericStabilizerRepresentation action b x)
  exact ⟨genericStabilizerScheme action b x⟩

/-- The stabilizer point classifier respects multiplication on every test scheme. -/
def genericStabilizerPoints (A : Over T) :
    (A ⟶ (genericStabilizerGroup action b x).X) ≃* stabilizerPointSubgroup action b x A := by
  letI := GrpObj.ofRepresentableBy (genericStabilizerScheme action b x)
    (genericStabilizerFunctor action b x) (genericStabilizerRepresentation action b x)
  let e := yonedaGrpObjIsoOfRepresentableBy (genericStabilizerScheme action b x)
    (genericStabilizerFunctor action b x) (genericStabilizerRepresentation action b x)
  exact { toEquiv := genericStabilizerSchemePoints action b x A
          map_mul' := fun g h => (e.hom.app (op A)).hom.map_mul g h }

/-- The multiplicative point classifier commutes with every test morphism. -/
theorem genericStabilizerPoints_natural {A B : Over T} (f : A ⟶ B)
    (q : B ⟶ (genericStabilizerGroup action b x).X) :
    genericStabilizerPoints action b x A (f ≫ q) =
      stabilizerPointMap action b x f (genericStabilizerPoints action b x B q) :=
  genericStabilizerSchemePoints_natural action b x f q

/-- Forgetting the fixing equation is a natural homomorphism to the group points. -/
def genericStabilizerForget : genericStabilizerFunctor action b x ⟶
    yonedaGrpObj (groupBaseChange G b).X where
  app A := GrpCat.ofHom ((groupBaseChangePointsMulEquiv G b A.unop).symm.toMonoidHom.comp
    (stabilizerPointSubgroup action b x A.unop).subtype)
  naturality {A B} f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    apply (schemeOverBaseChangePoints G.X b _).injective
    change schemeOverBaseChangePoints G.X b _
        ((groupBaseChangePointsMulEquiv G b _).symm
          (stabilizerPointMap action b x f.unop g).val) =
      schemeOverBaseChangePoints G.X b _
        (f.unop ≫ (groupBaseChangePointsMulEquiv G b _).symm g.val)
    rw [schemeOverBaseChangePoints_natural]
    change (groupBaseChangePointsMulEquiv G b _)
        ((groupBaseChangePointsMulEquiv G b _).symm _) =
      (Over.map b).map f.unop ≫ (groupBaseChangePointsMulEquiv G b _)
        ((groupBaseChangePointsMulEquiv G b _).symm _)
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rfl

/-- The actual stabilizer subgroup morphism into the base-changed group. -/
def genericStabilizerInclusion : genericStabilizerGroup action b x ⟶ groupBaseChange G b := by
  letI := GrpObj.ofRepresentableBy (genericStabilizerScheme action b x)
    (genericStabilizerFunctor action b x) (genericStabilizerRepresentation action b x)
  exact yonedaGrpFullyFaithful.preimage
    ((yonedaGrpObjIsoOfRepresentableBy (genericStabilizerScheme action b x)
      (genericStabilizerFunctor action b x) (genericStabilizerRepresentation action b x)).hom ≫
        genericStabilizerForget action b x)

/-- The subgroup morphism has the actual scheme equalizer inclusion as underlying map. -/
theorem genericStabilizerInclusion_hom :
    (genericStabilizerInclusion action b x).hom.hom =
      equalizer.ι (stabilizerOrbit action b x) (stabilizerConstant (G := G) b x) := by
  letI := GrpObj.ofRepresentableBy (genericStabilizerScheme action b x)
    (genericStabilizerFunctor action b x) (genericStabilizerRepresentation action b x)
  let n := (yonedaGrpObjIsoOfRepresentableBy (genericStabilizerScheme action b x)
    (genericStabilizerFunctor action b x) (genericStabilizerRepresentation action b x)).hom ≫
      genericStabilizerForget action b x
  have h := yonedaGrpFullyFaithful.map_preimage
    (X := genericStabilizerGroup action b x) (Y := groupBaseChange G b) n
  have hs := congrArg (fun tr => (tr.app (op (genericStabilizerScheme action b x))).hom (𝟙 _)) h
  change 𝟙 _ ≫ (genericStabilizerInclusion action b x).hom.hom =
    (groupBaseChangePointsMulEquiv G b _).symm
      (genericStabilizerSchemePoints action b x _ (𝟙 _)).val at hs
  rw [Category.id_comp] at hs
  rw [hs]
  change (schemeOverBaseChangePoints G.X b _).symm
    (schemeOverBaseChangePoints G.X b _ (𝟙 _ ≫ equalizer.ι _ _)) = _
  rw [Equiv.symm_apply_apply, Category.id_comp]

/-- A separated acted-on scheme gives a closed stabilizer subgroup inclusion. -/
theorem genericStabilizerInclusion_isClosedImmersion [IsSeparated X.hom] :
    IsClosedImmersion (genericStabilizerInclusion action b x).hom.hom.left := by
  rw [genericStabilizerInclusion_hom]
  haveI : IsSeparated (schemeOverBaseChange X b).hom := by
    change IsSeparated (pullback.snd X.hom b)
    infer_instance
  infer_instance

end
end SHIGURE.StackGeometry
