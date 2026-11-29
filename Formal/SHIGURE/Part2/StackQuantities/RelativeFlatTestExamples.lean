import Formal.SHIGURE.Part2.StackQuantities.RelativeFlatTests
import Formal.SHIGURE.Part2.Quotient.RepresentedSchemeFibers
import Formal.SHIGURE.Part2.Schemes.StackAtlasGroupoid
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Genuine positive and negative original flat tests

The integer identity test satisfies the actual structural predicate. The
closed characteristic-two test does not: its original represented fiber
recovers its native scheme map, whose coefficient module has two-torsion.
-/

noncomputable section
namespace SHIGURE.StackQuantities.RelativeFlatTestExamples
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
open SHIGURE.StackGeometry
attribute [local instance] uliftCategory
universe u

/-- Parallel morphisms in a represented fiber are unique. -/
private instance representedHomSubsingleton {A : Type u}
    (a b : ULift.{u+1} (Discrete A)) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (a.down ⟶ b.down))

/-- The original represented two-fiber of a scheme map against the identity point. -/
private abbrev mapIdentityFiber {S X : Scheme.{u}} (g : S ⟶ X) :=
  twoFiberProduct (schemePoint (representedScheme X) ⟨⟨g⟩⟩)
    (schemePoint (representedScheme X) (representedIdentityPoint X))

/-- Every actual fiber comparison records the native commuting equation. -/
private theorem mapIdentityFiber_comm {S X Y : Scheme.{u}} (g : S ⟶ X)
    (z : Fiber (mapIdentityFiber g) Y) :
    z.obj.left.down.as ≫ g = z.obj.right.down.as := by
  have h := Discrete.eq_of_hom z.obj.hom
  change z.obj.left.down.as ≫ g = z.obj.right.down.as ≫ 𝟙 X at h
  exact h.trans (Category.comp_id _)

/-- An original scheme map gives its complete canonical fiber object. -/
private def mapIdentityFiberPoint {S X Y : Scheme.{u}} (g : S ⟶ X) (a : Y ⟶ S) :
    Fiber (mapIdentityFiber g) Y := by
  let l : Fiber (representedScheme S) Y := ⟨⟨a⟩⟩
  let r : Fiber (representedScheme X) Y := ⟨⟨a ≫ g⟩⟩
  have he : ((schemePoint (representedScheme X) ⟨⟨g⟩⟩).app (.mk (op Y))).toFunctor.obj l =
      ((schemePoint (representedScheme X) (representedIdentityPoint X)).app
        (.mk (op Y))).toFunctor.obj r := by
    apply ULift.ext
    apply Discrete.ext
    change a ≫ g = (a ≫ g) ≫ 𝟙 X
    exact (Category.comp_id _).symm
  exact ⟨⟨l,r,(eqToIso he).hom⟩,inferInstance⟩

/-- Equality of first coordinates produces an isomorphism of the full original fibers. -/
private def mapIdentityFiberIso {S X Y : Scheme.{u}} (g : S ⟶ X)
    (z w : Fiber (mapIdentityFiber g) Y) (h : z.obj.left.down.as = w.obj.left.down.as) :
    z ≅ w := by
  have hr : z.obj.right.down.as = w.obj.right.down.as :=
    (mapIdentityFiber_comm g z).symm.trans
      ((congrArg (· ≫ g) h).trans (mapIdentityFiber_comm g w))
  let l : z.obj.left ≅ w.obj.left := eqToIso (ULift.ext _ _ (Discrete.ext h))
  let r : z.obj.right ≅ w.obj.right := eqToIso (ULift.ext _ _ (Discrete.ext hr))
  exact ObjectProperty.isoMk _ (Comma.isoMk l r (Subsingleton.elim _ _))

/-- Any genuine representation of this complete fiber is the original source scheme. -/
private def mapIdentityRepresentationIso {S X : Scheme.{u}} (g : S ⟶ X)
    (r : SchemeRepresentationOver (mapIdentityFiber g)
      (twoFiberProjection₂ (schemePoint (representedScheme X) ⟨⟨g⟩⟩)
        (schemePoint (representedScheme X) (representedIdentityPoint X)))) : r.total ≅ S := by
  let a : r.total ⟶ S := r.universal.obj.left.down.as
  let z := mapIdentityFiberPoint g (𝟙 S)
  let b : S ⟶ r.total := r.classify z
  refine ⟨a,b,?_,?_⟩
  · have h := r.classify_eq_of_iso
      (mapIdentityFiberIso g (((mapIdentityFiber g).map a.op.toLoc).toFunctor.obj z)
        r.universal (by change a ≫ 𝟙 S = a; exact Category.comp_id _))
    exact (r.classify_pullback a z).symm.trans (h.trans r.classify_universal)
  · have h := Discrete.eq_of_hom (r.universalPullbackIso z).hom.hom.left
    change b ≫ a = 𝟙 S at h
    exact h

/-- Actual structural flatness of a represented test implies native flatness
of its original scheme map, by comparison with its full represented fiber. -/
theorem flat_of_represented_isFlatTest {S X : Scheme.{u}} (g : S ⟶ X)
    (flat : PrimitiveStructureOnStack.IsFlatTest
      (⟨S,⟨⟨g⟩⟩⟩ : CoGrothendieck (representedScheme X))) : Flat g := by
  obtain ⟨r,hr⟩ := flat X (representedIdentityPoint X)
  let e := mapIdentityRepresentationIso g r
  have hp : r.universal.obj.right.down.as = r.projection := r.universal_projection
  have hproj : e.hom ≫ g = r.projection := (mapIdentityFiber_comm g r.universal).trans hp
  have hg : e.inv ≫ r.projection = g := by
    rw [← hproj, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  letI : Flat r.projection := hr.1
  rw [← hg]
  infer_instance

/-- The actual identity test of the represented integer scheme. -/
def integerIdentityTest :
    CoGrothendieck (representedScheme (Spec (CommRingCat.of ℤ))) :=
  ⟨Spec (CommRingCat.of ℤ),representedIdentityPoint _⟩

/-- The integer identity is a genuine positive instance of the original predicate. -/
theorem integerIdentityTest_isFlatTest :
    PrimitiveStructureOnStack.IsFlatTest integerIdentityTest := by
  intro T t
  obtain ⟨r,hr⟩ := representedIdentityPoint_fppf (Spec (CommRingCat.of ℤ)) T t
  exact ⟨r,hr.1,hr.2.1⟩

/-- The closed arithmetic fiber retains its original integer coefficient map. -/
private def binaryToInteger : Spec (CommRingCat.of (ZMod 2)) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))

/-- The actual characteristic-two test over the represented integer scheme. -/
def characteristicTwoTest :
    CoGrothendieck (representedScheme (Spec (CommRingCat.of ℤ))) :=
  ⟨Spec (CommRingCat.of (ZMod 2)),⟨⟨binaryToInteger⟩⟩⟩

/-- Two-torsion in the coefficient module obstructs flatness of this native map. -/
private theorem binaryToInteger_not_flat : ¬ Flat binaryToInteger := by
  intro h
  have hring : (Int.castRingHom (ZMod 2)).Flat :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Flat)
      (φ := CommRingCat.ofHom (Int.castRingHom (ZMod 2)))).mp h
  change (algebraMap ℤ (ZMod 2)).Flat at hring
  letI : Module.Flat ℤ (ZMod 2) := RingHom.flat_algebraMap_iff.mp hring
  have regular : IsRegular (2 : ℤ) := (isRegular_iff_ne_zero).2 (by decide)
  have injective : Function.Injective (fun x : ZMod 2 => (2 : ℤ) • x) :=
    Module.Flat.isSMulRegular_of_isRegular regular
  have bad : (1 : ZMod 2) = 0 := injective (by decide)
  exact one_ne_zero bad

/-- This concrete nonflat test fails the actual structural predicate, unconditionally. -/
theorem characteristicTwoTest_not_isFlatTest :
    ¬ PrimitiveStructureOnStack.IsFlatTest characteristicTwoTest := by
  intro h
  exact binaryToInteger_not_flat (flat_of_represented_isFlatTest binaryToInteger h)


end SHIGURE.StackQuantities.RelativeFlatTestExamples
