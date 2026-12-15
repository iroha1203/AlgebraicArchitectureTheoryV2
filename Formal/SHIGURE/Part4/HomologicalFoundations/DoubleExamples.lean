import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleExact
import Formal.SHIGURE.Part4.HomologicalFoundations.TransExamples

/-! # The projection of the double resolution has nonzero kernel and image (C.1) -/

namespace SHIGURE.Transitivity
open PolynomialResolution CategoryTheory
universe u

/-- An explicitly supplied polynomial algebra structure with the usual
coefficient embedding still gives nonzero forms. -/
private theorem polynomial_nontrivial (P A ι : Type u) [CommRing P] [CommRing A]
    [Nontrivial A] [Algebra (MvPolynomial ι P) A] (i : ι)
    (t : Algebra P (MvPolynomial ι P)) (ht : t = polyBase P P ι) :
    letI := t
    Nontrivial (Forms P (MvPolynomial ι P) A) := by
  subst t
  exact ⟨_, _, variable_ne_zero P ι A i⟩

variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- The relative polynomial variables supply a nonzero differential. -/
private theorem upper_nontrivial [Nontrivial A] (i j : ℕ) :
    Nontrivial ((Tower.relative A).obj (pair f i (j+1))) := by
  let T := pair f i (j+1)
  letI : Algebra (MvPolynomial (stage (target f i) j) (stage B i)) A := T.aug.toAlgebra
  let t : Algebra (stage B i) (MvPolynomial (stage (target f i) j) (stage B i)) :=
    T.base.toAlgebra
  have ht : t = polyBase (stage B i) (stage B i) (stage (target f i) j) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  exact polynomial_nontrivial (stage B i) A (stage (target f i) j) 0 t ht

/-- The first polynomial stage already has nonzero differentials. -/
private theorem lower_nontrivial [Nontrivial A] (i j : ℕ) :
    Nontrivial ((Tower.lower A).obj (pair f (i+1) j)) := by
  let T := pair f (i+1) j
  letI : Algebra (MvPolynomial (stage B i) k) A := (T.aug.comp T.base).toAlgebra
  exact polynomial_nontrivial k A (stage B i) 0 (stage B (i+1)).algebra rfl

/-- A short exact sequence with both endpoints nontrivial has two
types of nonzero elements in the middle. -/
private theorem separates {X Y Z : ModuleCat.{u} A} (u : X ⟶ Y) (v : Y ⟶ Z)
    (h : Function.Injective u ∧ Function.Exact u v ∧ Function.Surjective v)
    (hx : Nontrivial X) (hz : Nontrivial Z) :
    (∃ x, x ≠ 0 ∧ v x = 0) ∧ (∃ y, v y ≠ 0) := by
  obtain ⟨x, hne⟩ := exists_ne (0 : X)
  obtain ⟨z, hn⟩ := exists_ne (0 : Z)
  obtain ⟨y, hy⟩ := h.2.2 z
  exact ⟨⟨u x, fun e => hne (h.1 (e.trans (map_zero u.hom).symm)), h.2.1.apply_apply_eq_zero x⟩,
    ⟨y, fun e => hn (hy.symm.trans e)⟩⟩

/-- A nonzero coefficient algebra detects both terms in each bidegree.
The middle term has a nonzero element killed by the projection, and
another whose projection does not vanish. -/
theorem projection_separates [Nontrivial A] (p : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) :
    (∃ x, x ≠ 0 ∧ (secondMap f).app p x = 0) ∧ (∃ y, (secondMap f).app p y ≠ 0) := by
  exact separates ((firstMap f).app p) ((secondMap f).app p) (resolution_short_exact f p)
    (lower_nontrivial f p.1.unop.len (p.2.unop.len + 1))
    (upper_nontrivial f (p.1.unop.len + 1) p.2.unop.len)

end SHIGURE.Transitivity
