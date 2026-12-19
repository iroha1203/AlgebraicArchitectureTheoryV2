import Formal.SHIGURE.Part5.Transport.CompatibilityStrict
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals

/-!
# 構成14.10c　実現関手を介する標準比較

## Implementation notes

第8章の貼り合わせを因子ごとに照合し、充満忠実性で反映する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open PolynomialIndexedNativeComparisons
namespace Compatibility
variable [Algebra k R] [Algebra k S] [Algebra k U]
variable {C₀ C₁ C₂ C₃ D₀ D₁ D₂ D₃ : Type*}
  [Category C₀] [Category C₁] [Category C₂] [Category C₃]
  [Category D₀] [Category D₁] [Category D₂] [Category D₃]

open CategoryTheory.Functor EvaluationSquare

/-- 標準比較を四つの実現関手で貼り合わせた第8章の比較。 -/
theorem image
    (E₀ : C₀ ⥤ D₀) (E₁ : C₁ ⥤ D₁) (E₂ : C₂ ⥤ D₂) (E₃ : C₃ ⥤ D₃)
    (F : C₀ ⥤ C₁) (G : C₀ ⥤ C₂) (H : C₁ ⥤ C₃) (J : C₂ ⥤ C₃)
    (f : D₀ ⥤ D₁) (g : D₀ ⥤ D₂) (h : D₁ ⥤ D₃) (j : D₂ ⥤ D₃)
    (eF : E₀ ⋙ f ≅ F ⋙ E₁) (eG : E₀ ⋙ g ≅ G ⋙ E₂)
    (eH : E₁ ⋙ h ≅ H ⋙ E₃) (eJ : E₂ ⋙ j ≅ J ⋙ E₃)
    (square : f ⋙ h ≅ g ⋙ j)
    {p : E₀ ⋙ f = F ⋙ E₁} {q : E₀ ⋙ g = G ⋙ E₂}
    {r : E₁ ⋙ h = H ⋙ E₃} {s : E₂ ⋙ j = J ⋙ E₃} {t : f ⋙ h = g ⋙ j}
    (a : eF = eqToIso p) (b : eG = eqToIso q) (c : eH = eqToIso r)
    (d : eJ = eqToIso s) (w : square = eqToIso t) :
    ∃ e : (F ⋙ H) ⋙ E₃ = (G ⋙ J) ⋙ E₃,
      imageIso E₀ E₁ E₂ E₃ F G H J f g h j eF eG eH eJ square = eqToIso e := by
  have l := left _ F (show eH.symm = eqToIso r.symm from congrArg Iso.symm c)
  have m := right _ h (show eF.symm = eqToIso p.symm from congrArg Iso.symm a)
  have n := left _ E₀ w
  have o := right _ j b
  have z := left _ G d
  have v₁ := paste _ _ z (show (associator G J E₃).symm =
    eqToIso (Functor.assoc G J E₃).symm from rfl)
  have v₂ := paste _ _ o (paste _ _ (show associator G E₂ j =
    eqToIso (Functor.assoc G E₂ j) from rfl) v₁)
  have v₃ := paste _ _ n (paste _ _ (show (associator E₀ g j).symm =
    eqToIso (Functor.assoc E₀ g j).symm from rfl) v₂)
  have v₄ := paste _ _ m (paste _ _ (show associator E₀ f h =
    eqToIso (Functor.assoc E₀ f h) from rfl) v₃)
  have v₅ := paste _ _ l (paste _ _ (show (associator F E₁ h).symm =
    eqToIso (Functor.assoc F E₁ h).symm from rfl) v₄)
  have v₆ := paste _ _ (show associator F H E₃ = eqToIso (Functor.assoc F H E₃) from rfl) v₅
  exact ⟨_,v₆⟩

/-- 充満忠実な実現関手による標準比較の逆像。 -/
theorem reflect (E : C₃ ⥤ D₃) (fully : E.FullyFaithful)
    {L M : C₀ ⥤ C₃} (e : L ⋙ E ≅ M ⋙ E) (p : L = M)
    (a : ∃ q : L ⋙ E = M ⋙ E, e = eqToIso q) :
    reflectIso E fully e = eqToIso p := by
  subst M
  obtain ⟨q,rfl⟩ := a
  apply Iso.ext
  apply NatTrans.ext
  funext x
  apply fully.map_injective
  change E.map (fully.preimage (𝟙 _)) = E.map (𝟙 _)
  rw [fully.map_preimage, E.map_id]


end Compatibility
end SHIGURE.Transport.Constraint
