import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialGenerators

/-!
# Extra degeneracy on the underlying sets of the resolution (C.1)

Implementation notes. The set map naming a polynomial does not preserve
zero over a nonzero base. We apply the extra degeneracy after forgetting
the linear structure and retain the original augmented module object.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open CategoryTheory Simplicial Opposite
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Underlying k-modules of commutative k-algebras. -/
abbrev underlying (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ ModuleCat.{u} k :=
  forget₂ _ (AlgCat.{u} k) ⋙ forget₂ _ _

/-- The augmented simplicial module underlying the polynomial resolution. -/
abbrev modules : SimplicialObject.Augmented (ModuleCat.{u} k) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj (underlying k)).obj (augmented A)

/-- Extra degeneracy in Appendix C.1, including the identities at the
augmentation and the compatibility with all ordinary degeneracies. -/
def extra : SimplicialObject.Augmented.ExtraDegeneracy
    (((SimplicialObject.Augmented.whiskering _ _).obj
      (forget (ModuleCat.{u} k))).obj (modules A)) where
  s' := (name A 0)
  s n := (name A (n+1))
  s'_comp_ε := by
    ext x
    change pull A (empty 1) (name A 0 x) = x
    rw [augmentation_eval, evaluate_name]
  s₀_comp_δ₁ := by
    ext x
    exact second_face A x
  s_comp_δ₀ n := by
    ext x
    change pull A (SimplexCategory.δ (0 : Fin (n+2))).toOrderHom (name A (n+1) x) = x
    rw [first_face]
    exact evaluate_name A (n+1) x
  s_comp_δ n i := by
    ext x
    exact face_name A n i x
  s_comp_σ n i := by
    ext x
    exact degeneracy_name A n i x

end SHIGURE.PolynomialResolution
