import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! # Degreewise criteria for the short exact sequence in (11.6) -/

namespace SHIGURE.Ariadne.Mayer

open CategoryTheory

universe u v w s

/-- Transfer the gluing and zero-extension arguments for (11.6) to a short complex
in `Ab`. The two commuting squares identify its arrows with the restriction pair
and the difference map in cochain coordinates. -/
theorem short_of_equiv {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : ShortComplex Ab.{s}) (e : S.X₁ ≃+ A) (f : S.X₂ ≃+ B) (g : S.X₃ ≃+ C)
    (p : A →+ B) (q : B →+ C)
    (hp : ∀ x, f (S.f x) = p (e x)) (hq : ∀ y, g (S.g y) = q (f y))
    (h : Function.Injective p ∧ Function.Exact p q ∧ Function.Surjective q) :
    S.ShortExact where
  exact := by
    apply S.ab_exact_iff.mpr
    intro y hy
    have hzero : q (f y) = 0 := by rw [← hq, hy, map_zero]
    obtain ⟨a, ha⟩ := (h.2.1 (f y)).mp hzero
    refine ⟨e.symm a, f.injective ?_⟩
    rw [hp, e.apply_symm_apply, ha]
  mono_f := by
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro x y hxy
    apply e.injective
    apply h.1
    rw [← hp, ← hp, hxy]
  epi_g := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨b, hb⟩ := h.2.2 (g z)
    refine ⟨f.symm b, g.injective ?_⟩
    rw [hq, f.apply_symm_apply, hb]

/-- In degrees above the cells of (11.6), all three cochain groups are trivial.
The zero cochain supplies both preimages in the short exactness criterion. -/
theorem short_trivial (S : ShortComplex Ab.{s}) [Subsingleton S.X₁] [Subsingleton S.X₂]
    [Subsingleton S.X₃] : S.ShortExact where
  exact := S.ab_exact_iff.mpr fun _ _ => ⟨0, Subsingleton.elim _ _⟩
  mono_f := (AddCommGrpCat.mono_iff_injective _).mpr fun _ _ _ => Subsingleton.elim _ _
  epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr fun _ => ⟨0, Subsingleton.elim _ _⟩

end SHIGURE.Ariadne.Mayer
