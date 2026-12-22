import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.Over

/-! # The site of all test algebras over a coefficient ring (Theorem 22.2a)

## Implementation notes

The category of algebras is the under category of the coefficient ring.
This keeps an arbitrary structural homomorphism, including maps to the
zero ring. The opposite category indexes affine schemes. Its presheaves
therefore act covariantly on the original ring homomorphisms.

The relative spectrum functor is fully faithful. We use the actual affine
open cover of each relative scheme to establish density. Its small index
type is important for extending sheaves of small sets on this large site.
-/

namespace SHIGURE.Reconstruction.AffineTests

open CategoryTheory AlgebraicGeometry Opposite

universe u

noncomputable section

variable (R : CommRingCat.{u})

/-- Each test consists of one coefficient map to an arbitrary commutative ring. -/
abbrev Site := (Under R)ᵒᵖ

/-- The relative spectrum functor on every test algebra and every algebra map. -/
def spectrum : Site R ⥤ Over (Spec R) :=
  (Over.opEquivOpUnder R).inverse ⋙ Over.post Scheme.Spec

/-- Every relative map of spectra comes from an algebra homomorphism. -/
instance full : (spectrum R).Full :=
  inferInstanceAs (((Over.opEquivOpUnder R).inverse ⋙
    Over.post (X := op R) Scheme.Spec).Full)

/-- Relative spectrum maps distinguish the given ring homomorphisms. -/
instance faithful : (spectrum R).Faithful :=
  inferInstanceAs (((Over.opEquivOpUnder R).inverse ⋙
    Over.post (X := op R) Scheme.Spec).Faithful)

/-- Its structural map is the one specified by the test. -/
theorem spectrum_hom (S : Under R) : ((spectrum R).obj (op S)).hom = Spec.map S.hom := rfl

/-- On transport indices this is the spectrum of the ring homomorphism. -/
theorem spectrum_map {S T : Under R} (g : S ⟶ T) :
    ((spectrum R).map g.op).left = Spec.map g.right := rfl

/-- The relative Hom contains exactly the coefficient-preserving ring maps. -/
def homEquiv (S T : Under R) :
    (S ⟶ T) ≃ ((spectrum R).obj (op T) ⟶ (spectrum R).obj (op S)) :=
  let e : (S ⟶ T) ≃ (op T ⟶ op S) :=
    ⟨fun f => f.op, fun f => f.unop, fun _ => rfl, fun _ => rfl⟩
  e.trans (Functor.FullyFaithful.ofFullyFaithful (spectrum R)).homEquiv

/-- A spectrum over the base defines a test algebra by full faithfulness of Spec. -/
def testOf {A : CommRingCat.{u}} (g : Spec A ⟶ Spec R) : Site R :=
  op (Under.mk (Spec.preimage g))

/-- The resulting test has the original structural map. -/
theorem testOf_hom {A : CommRingCat.{u}} (g : Spec A ⟶ Spec R) :
    ((spectrum R).obj (testOf R g)).hom = g :=
  Spec.map_preimage g

variable (U : Over (Spec R))

/-- Each chart in the affine open cover is a test algebra. -/
def chart (i : U.left.affineOpenCover.I₀) : Site R :=
  testOf R (U.left.affineOpenCover.f i ≫ U.hom)

/-- The corresponding arrow of relative schemes. -/
def inclusion (i : U.left.affineOpenCover.I₀) : (spectrum R).obj (chart R U i) ⟶ U :=
  Over.homMk (U.left.affineOpenCover.f i) (testOf_hom R _).symm

/-- Membership of a relative map can be tested on the corresponding absolute sieve. -/
theorem over_mem {V : Over (Spec R)} (S : Sieve U) (g : V ⟶ U) :
    S g ↔ Sieve.overEquiv U S g.left := by
  have h := Sieve.overEquiv_symm_iff (Sieve.overEquiv U S) g
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- The actual chart arrows generate a covering sieve in the relative topology. -/
theorem chart_cover :
    Sieve.generate (Presieve.ofArrows _ (inclusion R U)) ∈
      (Scheme.zariskiTopology.over (Spec R)) U := by
  rw [GrothendieckTopology.mem_over_iff]
  refine Scheme.mem_grothendieckTopology_iff.mpr ⟨U.left.affineOpenCover.openCover, ?_⟩
  rintro _ _ ⟨i⟩
  apply (over_mem R U _ (inclusion R U i)).mp
  exact Sieve.le_generate _ _ (Presieve.ofArrows.mk i)

/-- Even on non-affine tests, a small family of affine test algebras suffices. -/
theorem small_cover :
    ∃ (I : Type u) (A : I → Site R) (f : ∀ i, (spectrum R).obj (A i) ⟶ U),
      Sieve.generate (Presieve.ofArrows _ f) ∈ (Scheme.zariskiTopology.over (Spec R)) U :=
  ⟨_, chart R U, inclusion R U, chart_cover R U⟩

/-- All relative test schemes are covered by spectra of the test algebras. -/
instance coverDense : (spectrum R).IsCoverDense (Scheme.zariskiTopology.over (Spec R)) where
  is_cover T := by
    refine (Scheme.zariskiTopology.over (Spec R)).superset_covering ?_ (chart_cover R T)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact Presieve.in_coverByImage _ (inclusion R T i)

/-- The topology on test algebras induced by the relative Zariski site. -/
abbrev topology := (spectrum R).inducedTopology (Scheme.zariskiTopology.over (Spec R))

/-- A sieve covers exactly when its image covers the relative spectrum. -/
theorem covers_iff {A : Site R} (S : Sieve A) :
    S ∈ topology R A ↔ S.functorPushforward (spectrum R) ∈
      (Scheme.zariskiTopology.over (Spec R)) ((spectrum R).obj A) :=
  Iff.rfl

end

end SHIGURE.Reconstruction.AffineTests
