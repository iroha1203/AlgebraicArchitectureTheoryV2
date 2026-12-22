import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientSections
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientGraphs
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.AffineAlgebraPoints

/-! # All actual algebra-sheaf maps of the equality carriers

## Implementation notes

The affine-point comparison of Part 3 and affine recovery of Part 2 identify
every algebra homomorphism with an actual morphism over the structure sheaf.
In particular this applies to the symmetric algebra quotients, and the
identification computes their direct-image maps on every principal open.
No morphisms are discarded by selecting only the ones presented by formulas.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent SchemeDescent.AffineAlgebraIdeals

noncomputable section

namespace Affine

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The affine-point bijection and the direct-image comparison cover every
morphism of these algebra sheaves. -/
def homs : (A →ₐ[R] B) ≃ (sheaf R A ⟶ sheaf R B) :=
  (affineAlgebraPointEquiv (R := R) A B).symm.trans
    (QuasiCoherentAlgebra.affineHomEquiv
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))

/-- The correspondence is the actual affine algebra-sheaf map on all opens. -/
theorem homs_apply (φ : A →ₐ[R] B) :
    homs R A B φ = algebraSheafMap (.of R) A φ :=
  QuasiCoherentAlgebra.affineHomEquiv_eq
    (Spec.map (CommRingCat.ofHom (algebraMap R A))) (specOverMap φ)

/-- Inverse of the full morphism comparison, computed on principal opens. -/
theorem localMap_inverse (φ : sheaf R A ⟶ sheaf R B) (f : R) (a : A) :
    localMap R φ f (algebraMap A (Sections R A f) a) =
      algebraMap B (Sections R B f) ((homs R A B).symm φ a) := by
  obtain ⟨g, rfl⟩ := (homs R A B).surjective φ
  rw [Equiv.symm_apply_apply, homs_apply, localMap_algebraMap]

/-- A composite induces the composite of actual sheaf maps. -/
theorem homs_comp {C : Type u} [CommRing C] [Algebra R C]
    (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) :
    homs R A C (ψ.comp φ) = homs R A B φ ≫ homs R B C ψ := by
  rw [homs_apply, homs_apply, homs_apply]
  have e : specOverMap (ψ.comp φ) = specOverMap ψ ≫ specOverMap φ := by
    apply Over.OverMorphism.ext
    exact Spec.map_comp (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom ψ.toRingHom)
  change directImageStructureMap (specOverMap (ψ.comp φ)) =
    directImageStructureMap (specOverMap φ) ≫ directImageStructureMap (specOverMap ψ)
  rw [e, directImageStructureMap_comp]

/-- The identity on the affine algebra induces the identity on the sheaf. -/
theorem homs_id : homs R A A (AlgHom.id R A) = 𝟙 (sheaf R A) := by
  have e : specOverMap (AlgHom.id R A) = 𝟙 (specOver (k := R) A) :=
    Over.OverMorphism.ext (Spec.map_id _)
  rw [homs_apply]
  change directImageStructureMap (specOverMap (AlgHom.id R A)) = _
  rw [e]
  exact directImageStructureMap_id (Spec.map (CommRingCat.ofHom (algebraMap R A)))

end Affine

variable {R : Type u} [CommRing R] {P Q U : Presentation R}

namespace Presentation

/-- The actual quasi-coherent quotient sheaf of Part 2. -/
abbrev algebra (P : Presentation R) :=
  quotientSheaf (CommRingCat.of R) (Sym R P.ambient) P.ideal

/-- No extra assumptions on the ideal are needed for quasi-coherence. -/
theorem algebra_quasiCoherent (P : Presentation R) :
    IsQuasiCoherentSheafAlgebra P.algebra :=
  quotientSheaf_quasiCoherent (CommRingCat.of R) _ _

/-- Passing to equations is the original affine algebra quotient map. -/
theorem algebra_quotient (P : Presentation R) :
    Affine.homs R _ _ P.classOf = quotientMap (CommRingCat.of R) _ P.ideal :=
  Affine.homs_apply _ _ _ P.classOf

end Presentation

namespace Graph

/-- Every actual algebra-sheaf map between these quotients corresponds to
a unique natural graph. -/
def algebraEquiv (P Q : Presentation R) : Graph P Q ≃ (Q.algebra ⟶ P.algebra) :=
  (equiv P Q).symm.trans (Affine.homs R Q.Coord P.Coord)

/-- The map of sheaves is computed by the pullback assembled at the universal test. -/
theorem algebraEquiv_apply (G : Graph P Q) :
    algebraEquiv P Q G = algebraSheafMap (.of R) Q.Coord G.pull :=
  Affine.homs_apply _ _ _ G.pull

/-- Compute the action on each original coordinate class over every principal open. -/
theorem algebra_localMap (G : Graph P Q) (f : R) (x : Q.Coord) :
    Affine.localMap R (algebraEquiv P Q G) f
      (algebraMap Q.Coord (Affine.Sections R Q.Coord f) x) =
        algebraMap P.Coord (Affine.Sections R P.Coord f) (G.pull x) := by
  rw [algebraEquiv_apply, Affine.localMap_algebraMap]

/-- Relational composition corresponds to actual composition over the structure sheaf. -/
theorem algebra_comp (G : Graph P Q) (H : Graph Q U) :
    algebraEquiv P U (G.comp H) = algebraEquiv Q U H ≫ algebraEquiv P Q G := by
  change Affine.homs R U.Coord P.Coord (G.comp H).pull = _
  rw [pull_comp]
  exact Affine.homs_comp R U.Coord Q.Coord H.pull G.pull

/-- Identity observations give the identity of the quotient sheaf. -/
theorem algebra_id (P : Presentation R) :
    algebraEquiv P P (identity P) = 𝟙 P.algebra := by
  change Affine.homs R P.Coord P.Coord (identity P).pull = _
  rw [pull_identity, Affine.homs_id]
  rfl

end Graph

end

end SHIGURE.Reconstruction.ProjectiveEquation
