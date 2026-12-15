import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# Normalized cycles of a split augmented simplicial set of modules (C.1, C.3)

Implementation notes. A polynomial generator indexed by zero need not be zero.
The extra degeneracy is therefore taken on underlying sets. Subtracting its
value at zero gives a lift with vanishing positive faces, without requiring
any linearity of the splitting. The differential on normalized chains is
the zeroth face.
-/

namespace SHIGURE.PolynomialResolution

open CategoryTheory Opposite Simplicial

universe u

variable {k : Type u} [CommRing k] (X : SimplicialObject.Augmented (ModuleCat.{u} k))
    (ed : SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering _ _).obj (forget (ModuleCat.{u} k))).obj X))

/-- View the extra degeneracy as a function between the carriers of the modules. -/
private def sectionAt (n : ℕ) : X.left _⦋n⦌ → X.left _⦋n+1⦌ := ed.s n

/-- Subtracting the value at zero preserves the section identity for the zeroth face. -/
private theorem first_face_sub (n : ℕ) (x : X.left _⦋n⦌) :
    (X.left.δ (0 : Fin (n+2))).hom (sectionAt X ed n x - sectionAt X ed n 0) = x := by
  have h (z : X.left _⦋n⦌) :
      (X.left.δ (0 : Fin (n+2))).hom (sectionAt X ed n z) = z :=
    congr_fun (ed.s_comp_δ₀ n) z
  rw [map_sub, h, h, sub_zero]

include ed

/-- The set-theoretic section of the augmentation gives surjectivity in degree zero. -/
theorem augmentation_surjective : Function.Surjective (X.hom.app (op ⦋0⦌)).hom :=
  fun x => ⟨ed.s' x, congr_fun ed.s'_comp_ε x⟩

/-- In degree zero the augmentation kernel is the image of the normalized differential. -/
theorem augmentation_eq_zero_iff (x : X.left _⦋0⦌) :
    (X.hom.app (op ⦋0⦌)).hom x = 0 ↔
      ∃ y : X.left _⦋1⦌, (X.left.δ (0 : Fin 2)).hom y = x ∧
        (X.left.δ (1 : Fin 2)).hom y = 0 := by
  constructor
  · intro hx
    refine ⟨_, first_face_sub X ed 0 x, ?_⟩
    have h (z : X.left _⦋0⦌) :
        (X.left.δ (1 : Fin 2)).hom (sectionAt X ed 0 z) =
          ed.s' ((X.hom.app (op ⦋0⦌)).hom z) :=
      congr_fun ed.s₀_comp_δ₁ z
    rw [map_sub, h, h, hx, map_zero, sub_self]
  · rintro ⟨y, rfl, hy⟩
    have he : X.left.δ (0 : Fin 2) ≫ X.hom.app (op ⦋0⦌) =
        X.left.δ (1 : Fin 2) ≫ X.hom.app (op ⦋0⦌) :=
      (X.hom.naturality (SimplexCategory.δ (0 : Fin 2)).op).trans
        (X.hom.naturality (SimplexCategory.δ (1 : Fin 2)).op).symm
    have h : (X.hom.app (op ⦋0⦌)).hom ((X.left.δ (0 : Fin 2)).hom y) =
        (X.hom.app (op ⦋0⦌)).hom ((X.left.δ (1 : Fin 2)).hom y) :=
      ConcreteCategory.congr_hom he y
    rw [h, hy, map_zero]

/-- In every positive degree the normalized cycles are exactly the zeroth faces
of normalized chains one degree higher. -/
theorem all_faces_eq_zero_iff (n : ℕ) (x : X.left _⦋n+1⦌) :
    (∀ i : Fin (n+2), (X.left.δ i).hom x = 0) ↔
      ∃ y : X.left _⦋n+2⦌, (X.left.δ (0 : Fin (n+3))).hom y = x ∧
        ∀ i : Fin (n+2), (X.left.δ i.succ).hom y = 0 := by
  constructor
  · intro hx
    refine ⟨_, first_face_sub X ed (n+1) x, ?_⟩
    intro i
    have h (z : X.left _⦋n+1⦌) :
        (X.left.δ i.succ).hom (sectionAt X ed (n+1) z) =
          sectionAt X ed n ((X.left.δ i).hom z) :=
      congr_fun (ed.s_comp_δ n i) z
    rw [map_sub, h, h, hx, map_zero, sub_self]
  · rintro ⟨y, rfl, hy⟩ i
    have h : (X.left.δ i).hom ((X.left.δ (0 : Fin (n+3))).hom y) =
        (X.left.δ (0 : Fin (n+2))).hom ((X.left.δ i.succ).hom y) :=
      ConcreteCategory.congr_hom (X.left.δ_comp_δ (Fin.zero_le i)).symm y
    rw [h, hy, map_zero]

end SHIGURE.PolynomialResolution
