import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialMoore
import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialCycles
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Exactness after normalization (Appendices C.1 and C.3)

Implementation notes. Work in the actual normalized Moore complex. Its
inclusion converts a cycle into an element killed by all faces. The extra
degeneracy supplies a normalized preimage on the underlying sets.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open CategoryTheory AlgebraicTopology Simplicial Opposite
universe u
variable {k : Type u} [CommRing k] (X : SimplicialObject.Augmented (ModuleCat.{u} k))
  (ed : SimplicialObject.Augmented.ExtraDegeneracy
    (((SimplicialObject.Augmented.whiskering _ _).obj (forget (ModuleCat.{u} k))).obj X))

/-- Normalization of an augmented simplicial module before adjoining its target. -/
abbrev normalized := (normalizedMooreComplex (ModuleCat.{u} k)).obj X.left

/-- Augmentation on the normalized degree zero term. -/
def projection : (normalized X).X 0 ⟶ X.right := incl X.left 0 ≫ X.hom.app (op ⦋0⦌)

/-- The differential of a normalized element is its zeroth face. -/
theorem incl_d_apply (n : ℕ) (y : (normalized X).X (n+1)) :
    incl X.left n ((normalized X).d (n+1) n y) =
      X.left.δ (0 : Fin (n+2)) (incl X.left (n+1) y) :=
  ConcreteCategory.congr_hom (incl_d X.left n) y

include ed

/-- The augmented normalized complex is surjective in degree zero. -/
theorem projection_surjective : Function.Surjective (projection X).hom :=
  (augmentation_surjective X ed).comp (incl_zero_surjective X.left)

/-- The relations in the augmentation are generated in degree one. -/
theorem projection_exact :
    Function.Exact ((normalized X).d 1 0).hom (projection X).hom := by
  intro x
  change (X.hom.app (op ⦋0⦌)).hom (incl X.left 0 x) = 0 ↔ _
  rw [augmentation_eq_zero_iff X ed]
  constructor
  · rintro ⟨y, hy, h⟩
    have hmem : ∀ i : Fin 1, X.left.δ i.succ y = 0 := by
      intro i
      rw [Subsingleton.elim i 0]
      exact h
    obtain ⟨z, rfl⟩ := (incl_range X.left 0 y).mpr hmem
    exact ⟨z, incl_injective X.left 0 ((incl_d_apply X 0 z).trans hy)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨incl X.left 1 z, (incl_d_apply X 0 z).symm,
      (incl_range X.left 0 _).mp ⟨z, rfl⟩ 0⟩

/-- Every cycle in positive degree has a preimage in the normalized complex. -/
theorem normalized_exact (n : ℕ) :
    Function.Exact ((normalized X).d (n+2) (n+1)).hom
      ((normalized X).d (n+1) n).hom := by
  intro x
  constructor
  · intro hx
    have h : ∀ i : Fin (n+2), (X.left.δ i).hom (incl X.left (n+1) x) = 0 := by
      intro i
      cases i using Fin.cases with
      | zero =>
        exact (incl_d_apply X n x).symm.trans
          ((congrArg (incl X.left n).hom hx).trans (map_zero _))
      | succ i => exact (incl_range X.left n _).mp ⟨x, rfl⟩ i
    obtain ⟨y, hy, hmem⟩ := (all_faces_eq_zero_iff X ed n _).mp h
    obtain ⟨z, rfl⟩ := (incl_range X.left (n+1) y).mpr hmem
    exact ⟨z, incl_injective X.left (n+1) ((incl_d_apply X (n+1) z).trans hy)⟩
  · rintro ⟨z, rfl⟩
    exact ConcreteCategory.congr_hom ((normalized X).d_comp_d (n+2) (n+1) n) z

/-- Positive exactness in the ambient abelian category of modules. -/
theorem normalized_exactAt (n : ℕ) : (normalized X).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact normalized_exact X ed n

end SHIGURE.PolynomialResolution
