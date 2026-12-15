import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentKProjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# The terms of Hom from the cotangent complex to a single module (C.1)

A cochain has only one possibly nonzero component, on the normalized
forms in the corresponding simplicial degree. The sign in the Hom
differential comes from mathlib's cohomological convention.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory CochainComplex HomComplex
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) (M : ModuleCat.{u} A)

/-- A coefficient module viewed as a complex in degree zero. -/
abbrev coefficient := (CochainComplex.singleFunctor _ 0).obj M

/-- Cochains are determined by the component on normalized forms. -/
def termEquiv (n : ℕ) :
    Cochain (cochain A) (coefficient A M) (n : ℤ) ≃+ ((full A).X n ⟶ M) :=
  (Cochain.toSingleEquiv (neg_add_cancel (n : ℤ))).trans
    ⟨Iso.homCongr (cochainXIso A n) (Iso.refl M), by
      intro f g
      simp [Iso.homCongr, Preadditive.comp_add]⟩

/-- Precomposition with the normalized differential gives the differential
of the Hom complex, with the cohomological sign in the target degree. -/
theorem delta_term (n : ℕ) (f : (full A).X n ⟶ M) :
    δ (n : ℤ) ((n+1 : ℕ) : ℤ) ((termEquiv A M n).symm f) =
      ((n+1 : ℕ) : ℤ).negOnePow •
        (termEquiv A M (n+1)).symm ((full A).d (n+1) n ≫ f) := by
  change δ _ _ (Cochain.toSingleMk (K := cochain A)
    ((cochainXIso A n).hom ≫ f ≫ 𝟙 M) (neg_add_cancel (n : ℤ))) = _
  rw [Cochain.δ_toSingleMk _ _ _ _ (neg_add_cancel ((n+1 : ℕ) : ℤ)), cochain_d]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id]
  simp [termEquiv, Cochain.toSingleEquiv, Iso.homCongr]

end SHIGURE.Cotangent
