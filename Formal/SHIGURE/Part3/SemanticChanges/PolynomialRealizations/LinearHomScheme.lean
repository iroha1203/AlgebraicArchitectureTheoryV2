import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearHomCoordinatePoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearHomFinitePresentation
import Formal.SHIGURE.Part2.AffineFoundations
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! # The scheme representing fixed natural linear changes

Theorem 7.8's actual universal residual quotient represents the independent
natural linear changes between the two given models. Affine test algebras use
full faithfulness of mathlib's spectrum functor. Arbitrary test schemes use
Appendix B.2 and their global sections with the structural base algebra.

## Implementation notes

The representing object is `specOver` of the coordinate ring. The two point
correspondences are composed with the already proved semantic correspondence.
The affine correspondence uses algebra maps into the given test algebra;
the general correspondence uses algebra maps into actual global sections.
Their comparison uses the canonical map into affine global sections, rather
than identifying those sections with the test algebra by definitional equality.
Finite source sorts and primitive families enter only the finite-presentation
result; affineness and both point correspondences need no finiteness hypotheses.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory Opposite AlgebraicGeometry

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁) (A : NaturalModel R T₀ m) (B : NaturalModel R T₁ n)
  (fixed : Set T₀.signature.SortType)
  (ranks : ∀ s ∈ fixed, n (i.onSort s) = m s)

/-- Theorem 7.8's representing relative scheme is the spectrum of the actual
universal preservation quotient for the supplied interpretation and models. -/
def linearHomScheme : Over (Spec (CommRingCat.of R)) :=
  specOver (LinearHomCoordinateRing i A B fixed ranks)

/-- The structural arrow of the representing scheme is the spectrum of the base
algebra map. This projection API exposes its mathlib scheme morphism. -/
@[simp]
theorem linearHomScheme_hom :
    (linearHomScheme i A B fixed ranks).hom =
      Spec.map (CommRingCat.ofHom
        (algebraMap R (LinearHomCoordinateRing i A B fixed ranks))) := rfl

/-- Full faithfulness of Spec over the base identifies coordinate algebra maps with affine test
points for Theorem 7.8. -/
private theorem linearHom_specOverMap_bijective
    (S : Type u) [CommRing S] [Algebra R S] :
    Function.Bijective
      (specOverMap : (LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S) →
        (specOver S ⟶ linearHomScheme i A B fixed ranks)) := by
  constructor
  · intro f g h
    apply AlgHom.coe_ringHom_injective
    exact congrArg CommRingCat.Hom.hom <| Spec.map_injective <|
      congrArg (fun a : specOver S ⟶ linearHomScheme i A B fixed ranks => a.left) h
  · intro f
    obtain ⟨g, hg⟩ := Scheme.Spec.map_surjective
      (X := op (CommRingCat.of S))
      (Y := op (CommRingCat.of (LinearHomCoordinateRing i A B fixed ranks))) f.left
    have hleft : Spec.map g.unop = f.left := hg
    have hw : CommRingCat.ofHom
        (algebraMap R (LinearHomCoordinateRing i A B fixed ranks)) ≫ g.unop =
        CommRingCat.ofHom (algebraMap R S) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hleft]
      exact Over.w f
    let a : LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S :=
      ⟨g.unop.hom,
        fun c => congrArg (fun q : CommRingCat.of R ⟶ CommRingCat.of S => q c) hw⟩
    exact ⟨a, Over.OverMorphism.ext hleft⟩

/-- Full faithfulness of spectrum, restricted by the relative commutativity
condition, recovers the actual coordinate algebra map of an affine test point. -/
def linearHomAffineAlgebraPointEquiv (S : Type u) [CommRing S] [Algebra R S] :
    (specOver S ⟶ linearHomScheme i A B fixed ranks) ≃
      (LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S) :=
  (Equiv.ofBijective specOverMap
    (linearHom_specOverMap_bijective i A B fixed ranks S)).symm

/-- The affine algebra-point correspondence reads back the original coordinate
map from the relative spectrum map it induces. -/
theorem linearHomAffineAlgebraPointEquiv_specOverMap
    (S : Type u) [CommRing S] [Algebra R S]
    (f : LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S) :
    linearHomAffineAlgebraPointEquiv i A B fixed ranks S (specOverMap f) = f :=
  (Equiv.ofBijective specOverMap
    (linearHom_specOverMap_bijective i A B fixed ranks S)).symm_apply_apply f

/-- Theorem 7.8: affine scheme points classify the full independent semantic
families, including their naturality on every algebra over the test algebra. -/
def affineLinearHomPointEquiv (S : Type u) [CommRing S] [Algebra R S] :
    (specOver S ⟶ linearHomScheme i A B fixed ranks) ≃
      LinearHomSemanticPoint i A B fixed ranks S :=
  (linearHomAffineAlgebraPointEquiv i A B fixed ranks S).trans
    (linearHomPointEquiv i A B fixed ranks S)

/-- The affine scheme correspondence on a coordinate algebra point agrees with
the independently proved coordinate-to-semantic equivalence. -/
theorem affineLinearHomPointEquiv_specOverMap
    (S : Type u) [CommRing S] [Algebra R S]
    (f : LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S) :
    affineLinearHomPointEquiv i A B fixed ranks S (specOverMap f) =
      linearHomPointEquiv i A B fixed ranks S f := by
  change linearHomPointEquiv i A B fixed ranks S
    (linearHomAffineAlgebraPointEquiv i A B fixed ranks S (specOverMap f)) = _
  rw [linearHomAffineAlgebraPointEquiv_specOverMap]

/-- Reading each universal variable from the coordinate map of an affine scheme
point recovers precisely its semantic matrix entry. -/
theorem linearHomAffineAlgebraPointEquiv_X
    (S : Type u) [CommRing S] [Algebra R S]
    (p : specOver S ⟶ linearHomScheme i A B fixed ranks)
    (v : UniversalMatrixVariable i.onSort m n fixed) :
    linearHomAffineAlgebraPointEquiv i A B fixed ranks S p
        (Ideal.Quotient.mkₐ R (linearHomResidualIdeal i A B fixed ranks)
          (MvPolynomial.X v)) =
      (affineLinearHomPointEquiv i A B fixed ranks S p).val.val.matrices
        v.1.val v.2.1 v.2.2 := by
  simpa only [Equiv.symm_apply_apply] using
    (linearHomPointEquiv_symm_X i A B fixed ranks S
      (linearHomPointEquiv i A B fixed ranks S
        (linearHomAffineAlgebraPointEquiv i A B fixed ranks S p)) v)

/-- Contravariance of Spec turns composition with a test algebra map into precomposition of scheme
points in Theorem 7.8. -/
private theorem linearHom_specOverMap_comp
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
    (f : LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S) (g : S →ₐ[R] S') :
    specOverMap (g.comp f) = specOverMap g ≫ specOverMap f := by
  apply Over.OverMorphism.ext
  exact Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)

/-- Theorem 7.8 affine test-algebra naturality: contravariant precomposition on
scheme points agrees with the independent transport of full semantic families. -/
theorem affineLinearHomPointEquiv_natural
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
    (p : specOver S ⟶ linearHomScheme i A B fixed ranks) (g : S →ₐ[R] S') :
    affineLinearHomPointEquiv i A B fixed ranks S' (specOverMap g ≫ p) =
      (affineLinearHomPointEquiv i A B fixed ranks S p).mapTestAlgebra
        i A B fixed ranks g := by
  obtain ⟨f, rfl⟩ := (linearHom_specOverMap_bijective i A B fixed ranks S).surjective p
  rw [← linearHom_specOverMap_comp, affineLinearHomPointEquiv_specOverMap,
    affineLinearHomPointEquiv_specOverMap]
  exact linearHomPointEquiv_natural i A B fixed ranks f g

/-- Appendix B.2 and theorem 7.8: arbitrary relative test schemes classify the
full semantic points over their structural algebra of actual global sections. -/
def linearHomSchemePointEquiv (T : Over (Spec (CommRingCat.of R))) :
    letI := globalSectionsAlgebra T
    (T ⟶ linearHomScheme i A B fixed ranks) ≃
      LinearHomSemanticPoint i A B fixed ranks Γ(T.left, ⊤) := by
  letI := globalSectionsAlgebra T
  exact (specOverPointEquiv T (LinearHomCoordinateRing i A B fixed ranks)).trans
    (linearHomPointEquiv i A B fixed ranks Γ(T.left, ⊤))

/-- The general test-scheme equivalence reads the actual global-section algebra
map supplied by Appendix B.2 before recovering the full semantic family. -/
theorem linearHomSchemePointEquiv_apply
    (T : Over (Spec (CommRingCat.of R))) (p : T ⟶ linearHomScheme i A B fixed ranks) :
    letI := globalSectionsAlgebra T
    linearHomSchemePointEquiv i A B fixed ranks T p =
      linearHomPointEquiv i A B fixed ranks Γ(T.left, ⊤)
        (specOverPointEquiv T (LinearHomCoordinateRing i A B fixed ranks) p) := rfl

/-- Theorem 7.8 with Appendix B.2 is natural for every morphism of relative
schemes, using the actual pullback on their global sections. -/
theorem linearHomSchemePointEquiv_natural
    {T T' : Over (Spec (CommRingCat.of R))}
    (f : T' ⟶ T) (p : T ⟶ linearHomScheme i A B fixed ranks) :
    letI := globalSectionsAlgebra T
    letI := globalSectionsAlgebra T'
    linearHomSchemePointEquiv i A B fixed ranks T' (f ≫ p) =
      (linearHomSchemePointEquiv i A B fixed ranks T p).mapTestAlgebra
        i A B fixed ranks (globalSectionsMap f) := by
  letI := globalSectionsAlgebra T
  letI := globalSectionsAlgebra T'
  rw [linearHomSchemePointEquiv_apply, specOverPointEquiv_precomp,
    linearHomPointEquiv_natural]
  rfl

/-- On an affine point induced by an algebra map, the general scheme equivalence
is the affine semantic point transported to actual affine global sections. -/
theorem linearHomSchemePointEquiv_specOverMap
    (S : Type u) [CommRing S] [Algebra R S]
    (f : LinearHomCoordinateRing i A B fixed ranks →ₐ[R] S) :
    letI := globalSectionsAlgebra (specOver (k := R) S)
    linearHomSchemePointEquiv i A B fixed ranks (specOver S) (specOverMap f) =
      (affineLinearHomPointEquiv i A B fixed ranks S (specOverMap f)).mapTestAlgebra
        i A B fixed ranks (specOverPointEquiv (specOver S) S (𝟙 _)) := by
  letI := globalSectionsAlgebra (specOver (k := R) S)
  rw [linearHomSchemePointEquiv_apply, affineLinearHomPointEquiv_specOverMap]
  have h := specOverPointEquiv_postcomp (specOver (k := R) S) (𝟙 _) f
  rw [Category.id_comp] at h
  rw [h, linearHomPointEquiv_natural]

/-- The representing object is an actual affine mathlib scheme, for all source
sort and primitive families in theorem 7.8. -/
instance linearHomScheme_isAffine : IsAffine (linearHomScheme i A B fixed ranks).left := by
  change IsAffine (Spec (CommRingCat.of (LinearHomCoordinateRing i A B fixed ranks)))
  infer_instance

/-- The structural morphism is affine, hence admits mathlib's affine-morphism API. -/
instance linearHomScheme_isAffineHom : IsAffineHom (linearHomScheme i A B fixed ranks).hom :=
  @isAffineHom_of_isAffine (linearHomScheme i A B fixed ranks).left
    (Spec (CommRingCat.of R)) (linearHomScheme i A B fixed ranks).hom
    (linearHomScheme_isAffine i A B fixed ranks) (isAffine_Spec _)

/-- The actual representing morphism is quasi-compact because it is affine. -/
instance linearHomScheme_quasiCompact :
    QuasiCompact (linearHomScheme i A B fixed ranks).hom := by infer_instance

/-- The actual representing morphism is quasi-separated, since its source is affine. -/
instance linearHomScheme_quasiSeparated :
    QuasiSeparated (linearHomScheme i A B fixed ranks).hom :=
  @QuasiSeparated.of_quasiSeparatedSpace (linearHomScheme i A B fixed ranks).left
    (Spec (CommRingCat.of R)) (linearHomScheme i A B fixed ranks).hom
    (@quasiSeparatedSpace_of_isAffine (linearHomScheme i A B fixed ranks).left
      (linearHomScheme_isAffine i A B fixed ranks))

/-- Theorem 7.8 finite presentation: finite source sorts, total primitives and
quantity primitives make the actual structure map locally of finite presentation.
Together with `linearHomScheme_quasiCompact`, this is mathlib's finite-presentation
condition for a scheme morphism. -/
instance linearHomScheme_locallyOfFinitePresentation
    [Finite T₀.signature.SortType] [Finite T₀.signature.Total] [Finite T₀.signature.Quantity] :
    LocallyOfFinitePresentation (linearHomScheme i A B fixed ranks).hom := by
  rw [linearHomScheme_hom]
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
  exact RingHom.finitePresentation_algebraMap.mpr
    (linearHomCoordinateRing_finitePresentation i A B fixed ranks)

end SHIGURE.PolynomialRealizations
