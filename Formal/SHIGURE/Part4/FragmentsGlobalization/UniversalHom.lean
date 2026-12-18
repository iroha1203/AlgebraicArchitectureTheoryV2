import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalDegrees
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionDegrees

/-! # The derived Hom complex of the signed free model

Proposition 13.7(4). The calculation uses the integer line with its given module action,
first over the universal algebra and then over the integers.

## Implementation notes

Compute on the K-projective models of the full complex and its
derived pullback, using the homotopy equivalences Pull.representatives
and Pull.pullback. The single target retains the standard Hom differential.
Dualizing by a direct sum instead of a product would lose residuals
such as the alternating sequence.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic CochainComplex HomComplex
namespace ProductHom
variable (R : Type) [CommRing R] [Module R ℤ]

/-- Hom from the free model to the integer line in degree zero. -/
abbrev dual := HomComplex (K R) ((singleFunctor _ 0).obj (ModuleCat.of R ℤ))

/-- Read a functional on each of the infinitely many generators. -/
def entries {M : ModuleCat R} (j : M ≅ ModuleCat.of R (F R)) :
    (M ⟶ ModuleCat.of R ℤ) ≃+ (ℕ → ℤ) where
  toFun g := fun n => g (j.inv (e R n))
  invFun x := j.hom ≫ ModuleCat.ofHom (Finsupp.lift ℤ R ℕ x)
  left_inv g := by
    apply (cancel_epi j.inv).mp
    rw [Iso.inv_hom_id_assoc]
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro n
    ext
    simp [e]
  right_inv x := by
    funext n
    simp [e]
  map_add' _ _ := rfl

/-- A functional is read on each generator in the chosen coordinates. -/
theorem entries_apply {M : ModuleCat R} (j : M ≅ ModuleCat.of R (F R))
    (g : M ⟶ ModuleCat.of R ℤ) (n : ℕ) : entries R j g n = g (j.inv (e R n)) := rfl

/-- The unrestricted sequence of values at the change coordinates. -/
def changes : (dual R).X 0 ≃+ (ℕ → ℤ) :=
  (Cochain.toSingleEquiv (p := 0) rfl).trans (entries R (changesIso R))

/-- The unrestricted sequence of values at the relations. -/
def relations : (dual R).X 1 ≃+ (ℕ → ℤ) :=
  (Cochain.toSingleEquiv (p := -1) (by decide)).trans (entries R (relationsIso R))

/-- Read a cochain concentrated on the change term. -/
theorem changes_single (f : (K R).X 0 ⟶ ModuleCat.of R ℤ) :
    changes R (Cochain.toSingleMk f (n := 0) rfl) = entries R (changesIso R) f :=
  congrArg (entries R (changesIso R)) ((Cochain.toSingleEquiv
    (K := K R) (p := 0) (q := 0) (n := 0) rfl).apply_symm_apply f)

/-- Read a cochain concentrated on the relation term. -/
theorem relations_single (f : (K R).X (-1) ⟶ ModuleCat.of R ℤ) :
    relations R (Cochain.toSingleMk f (q := 0) (n := 1) (by decide)) =
      entries R (relationsIso R) f :=
  congrArg (entries R (relationsIso R)) ((Cochain.toSingleEquiv
    (K := K R) (p := -1) (q := 0) (n := 1) (by decide)).apply_symm_apply f)

end ProductHom

end SHIGURE.Universal
