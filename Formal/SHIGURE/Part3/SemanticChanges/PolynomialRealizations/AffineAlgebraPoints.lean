import Formal.SHIGURE.Part2.AffineFoundations
import Mathlib.AlgebraicGeometry.Scheme

/-! # Algebra points of relative affine schemes

Appendix B.2 identifies general scheme points with maps into global sections.
For affine test schemes, full faithfulness of `Scheme.Spec` instead recovers
maps into the original test algebra. Both correspondences agree after the
canonical map into the actual global sections of its spectrum.

## Implementation notes

The relative condition is recovered from `Over.w` using faithfulness of Spec.
This avoids choosing an identification of affine global sections with the test
algebra. The only assumptions are commutative coefficient and test algebras;
no finiteness, nontriviality, or semantic-model data enter this helper.
-/

universe u

noncomputable section

namespace SHIGURE

open CategoryTheory Opposite AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- Full faithfulness of Spec restricts to relative affine schemes: `Over.w`
recovers precisely the algebra-map condition over the coefficient ring. -/
private theorem affine_specOverMap_bijective
    (A S : Type u) [CommRing A] [CommRing S] [Algebra R A] [Algebra R S] :
    Function.Bijective
      (specOverMap : (A →ₐ[R] S) → (specOver (k := R) S ⟶ specOver (k := R) A)) := by
  constructor
  · intro f g h
    apply AlgHom.coe_ringHom_injective
    exact congrArg CommRingCat.Hom.hom <| Spec.map_injective <|
      congrArg (fun a : specOver (k := R) S ⟶ specOver (k := R) A => a.left) h
  · intro f
    obtain ⟨g, hg⟩ := Scheme.Spec.map_surjective
      (X := op (CommRingCat.of S)) (Y := op (CommRingCat.of A)) f.left
    have hleft : Spec.map g.unop = f.left := hg
    have hw : CommRingCat.ofHom (algebraMap R A) ≫ g.unop =
        CommRingCat.ofHom (algebraMap R S) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hleft]
      exact Over.w f
    let a : A →ₐ[R] S :=
      ⟨g.unop.hom,
        fun c => congrArg (fun q : CommRingCat.of R ⟶ CommRingCat.of S => q c) hw⟩
    exact ⟨a, Over.OverMorphism.ext hleft⟩

/-- The affine-test form of Appendix B.2, recovering an actual algebra map
over `R` from a relative scheme morphism by full faithfulness of Spec. -/
def affineAlgebraPointEquiv
    (A S : Type u) [CommRing A] [CommRing S] [Algebra R A] [Algebra R S] :
    (specOver (k := R) S ⟶ specOver (k := R) A) ≃ (A →ₐ[R] S) :=
  (Equiv.ofBijective (specOverMap (k := R)) (affine_specOverMap_bijective (R := R) A S)).symm

/-- The affine correspondence recovers the algebra map inducing a spectrum
point. This is the forward computation API for `affineAlgebraPointEquiv`. -/
theorem affineAlgebraPointEquiv_specOverMap
    (A S : Type u) [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    (f : A →ₐ[R] S) :
    affineAlgebraPointEquiv (R := R) A S (specOverMap f) = f :=
  (Equiv.ofBijective (specOverMap (k := R)) (affine_specOverMap_bijective (R := R) A S)).symm_apply_apply f

/-- The inverse affine correspondence is the actual relative spectrum map,
giving the inverse computation API without an auxiliary choice of sections. -/
theorem affineAlgebraPointEquiv_symm
    (A S : Type u) [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    (f : A →ₐ[R] S) :
    (affineAlgebraPointEquiv (R := R) A S).symm f = specOverMap f := rfl

/-- Algebra-point naturality for the affine form of Appendix B.2:
precomposition by a relative spectrum map is postcomposition of algebra maps. -/
theorem affineAlgebraPointEquiv_precomp
    (A : Type u) [CommRing A] [Algebra R A]
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
    (p : specOver (k := R) S ⟶ specOver (k := R) A) (g : S →ₐ[R] S') :
    affineAlgebraPointEquiv (R := R) A S' (specOverMap g ≫ p) =
      g.comp (affineAlgebraPointEquiv (R := R) A S p) := by
  obtain ⟨f, rfl⟩ := (affine_specOverMap_bijective (R := R) A S).surjective p
  have h : specOverMap (g.comp f) = specOverMap g ≫ specOverMap f := by
    apply Over.OverMorphism.ext
    exact Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)
  rw [← h, affineAlgebraPointEquiv_specOverMap, affineAlgebraPointEquiv_specOverMap]

/-- The general Appendix B.2 correspondence agrees with the affine one after
the canonical algebra map from the test algebra to its actual global sections. -/
theorem affineAlgebraPointEquiv_globalSections
    (A S : Type u) [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    (p : specOver (k := R) S ⟶ specOver (k := R) A) :
    letI := globalSectionsAlgebra (specOver (k := R) S)
    specOverPointEquiv (specOver (k := R) S) A p =
      (specOverPointEquiv (specOver (k := R) S) S (𝟙 _)).comp (affineAlgebraPointEquiv (R := R) A S p) := by
  letI := globalSectionsAlgebra (specOver (k := R) S)
  obtain ⟨f, rfl⟩ := (affine_specOverMap_bijective (R := R) A S).surjective p
  rw [affineAlgebraPointEquiv_specOverMap]
  simpa only [Category.id_comp] using
    (specOverPointEquiv_postcomp (specOver (k := R) S) (𝟙 _) f)

end SHIGURE
