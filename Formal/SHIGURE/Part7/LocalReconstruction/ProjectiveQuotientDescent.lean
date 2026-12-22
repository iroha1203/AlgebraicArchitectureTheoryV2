import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientSections
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Gluing substitutions by the algebra-sheaf condition

## Implementation notes

The local input is a ring homomorphism on each principal open, compatible
on actual intersections. We glue the values at each original element via
the sheaf condition of the target affine algebra. All algebra identities
can be checked on the same principal cover. Localization at a single base
element then recovers the original local homomorphism on every section.
-/

universe u v

namespace SHIGURE.Reconstruction.ProjectiveEquation.Affine

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {ι : Type v} (f : ι → R)

/-- The spanning hypothesis really covers the coefficient spectrum. -/
theorem covers (h : Ideal.span (Set.range f) = ⊤) :
    (⊤ : (base R).Opens) ≤ ⨆ i, principal R (f i) :=
  (PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr h).ge

/-- All global functions are detected by restriction to this cover. -/
theorem detected (h : Ideal.span (Set.range f) = ⊤) {x y : B}
    (e : ∀ i, algebraMap B (Sections R B (f i)) x = algebraMap B (Sections R B (f i)) y) :
    x = y := by
  apply (global R B).injective
  exact (sheaf R B).right.eq_of_locally_eq' (fun i => principal R (f i)) ⊤
    (fun _ => homOfLE le_top) (covers f h) _ _ e

/-- Agreement on actual intersections, tested on all original elements.
Those elements determine the full arrow out of each localized algebra. -/
def Compatible (φ : ∀ i, Sections R A (f i) →+* Sections R B (f i)) : Prop :=
  ∀ a : A, TopCat.Presheaf.IsCompatible (sheaf R B).right.val
    (fun i => principal R (f i))
    (fun i => φ i (algebraMap A (Sections R A (f i)) a))

/-- Overlap agreement holds for any family induced by a global elementwise formula. -/
theorem compatible_of_global (φ : ∀ i, Sections R A (f i) →+* Sections R B (f i))
    (g : A →ₐ[R] B)
    (h : ∀ i a, φ i (algebraMap A (Sections R A (f i)) a) =
      algebraMap B (Sections R B (f i)) (g a)) :
    Compatible f φ := by
  intro a i j
  dsimp only
  rw [h, h]
  rfl

/-- All restrictions of a global substitution agree on the actual overlaps. -/
theorem compatible_localMap (g : A →ₐ[R] B) :
    Compatible f (fun i => localMap R (SchemeDescent.AffineAlgebraIdeals.algebraSheafMap
      (.of R) A g) (f i)) :=
  compatible_of_global f _ g fun i => localMap_algebraMap R g (f i)

/-- The sheaf condition, expressed back in the original coefficient algebra. -/
theorem glue_value (h : Ideal.span (Set.range f) = ⊤)
    (φ : ∀ i, Sections R A (f i) →+* Sections R B (f i))
    (overlap : Compatible f φ) (a : A) :
    ∃ b : B, ∀ i, algebraMap B (Sections R B (f i)) b =
      φ i (algebraMap A (Sections R A (f i)) a) := by
  obtain ⟨s, hs, _⟩ := (sheaf R B).right.existsUnique_gluing'
    (fun i => principal R (f i)) ⊤ (fun _ => homOfLE le_top)
    (covers f h) _ (overlap a)
  refine ⟨(global R B).symm s, fun i => ?_⟩
  rw [← restrict_global, RingEquiv.apply_symm_apply]
  exact hs i

/-- Compatible substitutions preserving the original coefficients glue
uniquely to an algebra map. The local equation is on all local sections. -/
theorem glue (h : Ideal.span (Set.range f) = ⊤)
    (φ : ∀ i, Sections R A (f i) →+* Sections R B (f i))
    (overlap : Compatible f φ)
    (coeff : ∀ i r, φ i (algebraMap A (Sections R A (f i)) (algebraMap R A r)) =
      algebraMap B (Sections R B (f i)) (algebraMap R B r)) :
    ∃! g : A →ₐ[R] B, ∀ i, localMap R
      (SchemeDescent.AffineAlgebraIdeals.algebraSheafMap (.of R) A g) (f i) = φ i := by
  choose v hv using glue_value f h φ overlap
  let g : A →ₐ[R] B := {
    toFun := v
    map_one' := detected f h fun i => by rw [hv, map_one, map_one, map_one]
    map_zero' := detected f h fun i => by rw [hv, map_zero, map_zero, map_zero]
    map_add' := fun x y => detected f h fun i => by
      rw [hv, map_add, map_add, map_add, hv, hv]
    map_mul' := fun x y => detected f h fun i => by
      rw [hv, map_mul, map_mul, map_mul, hv, hv]
    commutes' := fun r => detected f h fun i => by rw [hv, coeff] }
  refine ⟨g, ?_, ?_⟩
  · intro i
    apply section_ext R A (f i)
    intro x
    rw [localMap_algebraMap]
    exact hv x i
  · intro k hk
    apply AlgHom.ext
    intro x
    apply detected f h
    intro i
    rw [← localMap_algebraMap R k, hk i]
    exact (hv x i).symm

end

end SHIGURE.Reconstruction.ProjectiveEquation.Affine
