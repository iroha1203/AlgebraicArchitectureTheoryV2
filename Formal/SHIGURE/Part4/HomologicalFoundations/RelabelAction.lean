import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelOver

/-! # Agreement with the functor on towers (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Relabel
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Third
variable {T U : Tower A}

/-- On an algebra map the substitution agrees with change of rings. -/
theorem extend_right (g : T ⟶ U) (n : ℕ) :
    extend g.right n = (lift g (n+1)).right := by
  induction n with
  | zero =>
    apply name_ext (P := T.Q)
    intro x
    rw [extend_zero]
    exact (vary_name T.Q U.Q (RingHom.id k) g.right.toRingHom 0 x).symm
  | succ n ih =>
    apply name_ext (P := T.Q)
    intro x
    rw [extend_succ, ih]
    exact (vary_name T.Q U.Q (RingHom.id k) g.right.toRingHom (n+1) x).symm

/-- A genuine tower map acts by relabeling in all positive stages. -/
theorem lift_eq (g : T ⟶ U) (n : ℕ) :
    lift g (n+1) = bySet T U g.right g.over n := by
  apply Tower.Hom.ext <;> exact (extend_right g n).symm

/-- The target of the augmentation along the original vertical direction. -/
def basePoint (A : CommAlgCat.{u} k) := single A (AlgHom.id k A)

/-- Every tower maps to the fixed coefficient algebra. -/
def toPoint (T : Tower A) : T ⟶ basePoint A :=
  ⟨T.aug.comp T.base, T.aug, fun _ => rfl, fun _ => rfl⟩

/-- This augmentation is natural even when the lower stage changes. -/
theorem toPoint_natural (g : T ⟶ U) : g ≫ toPoint U = toPoint T := by
  apply Tower.Hom.ext
  · exact AlgHom.ext (Tower.over_left g)
  · exact AlgHom.ext g.over

end SHIGURE.Transitivity.Relabel
