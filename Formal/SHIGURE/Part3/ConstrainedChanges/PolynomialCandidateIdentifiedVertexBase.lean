import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeCoefficientBase

/-! # Theory labels after identifying bounded pullbacks

## Implementation notes

The bounded pullback comparison on a vertex is equality
transport. Eliminate those equalities before projecting the
actual model unit or compositor to the theory.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

variable {X Y Z : Scheme.{u}}

/-- The unit of Theorem 8.6 stays over the original theory
after the bounded-model identification of Definition 8.5. -/
theorem identifiedUnit_base {A B : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (i : (nativePolynomialPullback (𝟙 X)).obj A ≅ B)
    (hi : ∃ h, i = eqToIso h) :
    ∃ e, (i.inv ≫ (nativePolynomialPullbackUnit X).hom.app A).base = eqToHom e := by
  obtain ⟨h, rfl⟩ := hi
  subst B
  refine ⟨rfl, ?_⟩
  rw [eqToIso_refl, Iso.refl_inv, Category.id_comp]
  exact nativeUnit_base A

/-- Equality transports at the three vertices of Theorem 8.6
preserve the projected identity of the compositor. -/
private theorem projectPair {R S T : Type*} [Category R] [Category S] [Category T]
    (F : R ⥤ S) (π : S ⥤ T) {a b : R} {c d w : S}
    (i : a ≅ b) (j : F.obj b ≅ c) (k : w ≅ d) (m : F.obj a ⟶ w)
    (hi : ∃ h, i = eqToIso h) (hj : ∃ h, j = eqToIso h) (hk : ∃ h, k = eqToIso h)
    (hm : ∃ h, π.map m = eqToHom h) :
    ∃ e, π.map (j.inv ≫ F.map i.inv ≫ m ≫ k.hom) = eqToHom e := by
  obtain ⟨p, rfl⟩ := hi
  subst b
  obtain ⟨q, rfl⟩ := hj
  subst c
  obtain ⟨r, rfl⟩ := hk
  subst d
  simp only [eqToIso_refl, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [F.map_id, Category.id_comp]
  exact hm

/-- Theorem 8.6 preserves the theory on the whole composite
after the three specified bounded-model identifications. -/
theorem identifiedPair_base (f : Y ⟶ X) (g : Z ⟶ Y)
    {A : TotalCategory (sheafPolynomialDiagramSemantics X)}
    {B : TotalCategory (sheafPolynomialDiagramSemantics Y)}
    {C D : TotalCategory (sheafPolynomialDiagramSemantics Z)}
    (i : (nativePolynomialPullback f).obj A ≅ B)
    (j : (nativePolynomialPullback g).obj B ≅ C)
    (k : (nativePolynomialPullback (g ≫ f)).obj A ≅ D)
    (hi : ∃ h, i = eqToIso h) (hj : ∃ h, j = eqToIso h) (hk : ∃ h, k = eqToIso h) :
    ∃ e, (j.inv ≫ (nativePolynomialPullback g).map i.inv ≫
      (nativePullbackPair f g).hom.app A ≫ k.hom).base = eqToHom e :=
  projectPair (nativePolynomialPullback g)
    (Pseudofunctor.CoGrothendieck.forget (sheafPolynomialDiagramSemantics Z))
    i j k ((nativePullbackPair f g).hom.app A) hi hj hk ⟨rfl, nativePair_base f g A⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
