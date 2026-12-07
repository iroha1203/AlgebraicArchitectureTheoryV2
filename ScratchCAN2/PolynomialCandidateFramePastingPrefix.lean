import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapEndpoints

/-! # Diagnostic prefix: original frame pasting before actual chart inputs

This standalone slice contains exactly the existing category and native
frame-pasting proofs. The native readout is visible solely so the subsequent
actual-input slice can consume its checked artifact without rebuilding it.
The source is a verification snapshot, not a new production import.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations

/-- Frame composition equalities paste conjugation in one arbitrary
category. Equality elimination precedes every hom/inverse projection. -/
private theorem frameConjugation_paste
    {C : Type*} [Category* C] {U A B A' B' : C}
    (a : U ≅ A) (b : U ≅ B) (κA : A ≅ A') (κB : B ≅ B')
    (a' : U ≅ A') (b' : U ≅ B')
    (ha : a ≪≫ κA = a') (hb : b ≪≫ κB = b') (G : U ≅ U) :
    κA.hom ≫ (a'.inv ≫ G.hom ≫ b'.hom) ≫ κB.inv =
      a.inv ≫ G.hom ≫ b.hom := by
  cases ha
  cases hb
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The original endpoint readout pastes through pullback composition
before a concrete chart point or realized model is substituted. -/
theorem composedEndpoint_onSort
    {V : Theory.{u}} [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
    {rank : V.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds V.signature}
    {X₁ X₂ Y₁ Y₂ Z : Scheme.{u}}
    (A : SheafPolynomialModel X₁ V rank d) (B : SheafPolynomialModel X₂ V rank d)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X₁ (rank s) ≅ A.str.carrier s)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X₂ (rank s) ≅ B.str.carrier s)
    (f : Y₁ ⟶ X₁) (g : Y₂ ⟶ X₂) (p : Z ⟶ Y₁) (q : Z ⟶ Y₂)
    (c : SheafPolynomialEndpointIso (Interpretation.identity V)
      (A.pullback (p ≫ f)) (B.pullback (q ≫ g)))
    (G : PolynomialBasisFamily Γ(Z, ⊤) rank)
    (reading : ∀ s, (c.onSort s).hom =
      (canonicalPulledFrame rank A.str.carrier a (p ≫ f) s).inv ≫
        (polynomialBasisSheafAutomorphismMulEquiv Z rank G s).hom ≫
        (canonicalPulledFrame rank B.str.carrier b (q ≫ g) s).hom)
    (s : V.signature.SortType) :
    (polynomialEndpointModelIso (SheafPolynomialEndpointIso.conjugateByModelIso
      (A.pullbackCompIso f p) (B.pullbackCompIso g q) c)).hom.onSort s =
      (canonicalPulledFrame rank (A.pullback f).str.carrier
        (canonicalPulledFrame rank A.str.carrier a f) p s).inv ≫
      (polynomialBasisSheafAutomorphismMulEquiv Z rank G s).hom ≫
      (canonicalPulledFrame rank (B.pullback g).str.carrier
        (canonicalPulledFrame rank B.str.carrier b g) q s).hom := by
  have source := PolynomialCandidatePairwiseFrames.pulledFrame_comp rank A.str.carrier a f p s
  have target := PolynomialCandidatePairwiseFrames.pulledFrame_comp rank B.str.carrier b g q s
  have paste := frameConjugation_paste
    (canonicalPulledFrame rank (fun t => (Scheme.Modules.pullback f).obj (A.str.carrier t))
      (canonicalPulledFrame rank A.str.carrier a f) p s)
    (canonicalPulledFrame rank (fun t => (Scheme.Modules.pullback g).obj (B.str.carrier t))
      (canonicalPulledFrame rank B.str.carrier b g) q s)
    ((Scheme.Modules.pullbackComp p f).app (A.str.carrier s))
    ((Scheme.Modules.pullbackComp q g).app (B.str.carrier s))
    (canonicalPulledFrame rank A.str.carrier a (p ≫ f) s)
    (canonicalPulledFrame rank B.str.carrier b (q ≫ g) s)
    source target (polynomialBasisSheafAutomorphismMulEquiv Z rank G s)
  simp only [polynomialEndpointModelIso_hom, SheafPolynomialEndpointIso.conjugateByModelIso_onSort,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    sheafPolynomialCarrier, SheafPolynomialModel.pullbackCompIso_hom_onSort,
    SheafPolynomialModel.pullbackCompIso_inv_onSort, Interpretation.identity_onSort]
  rw [reading s]
  simpa only [Iso.app_hom, Iso.app_inv, SheafPolynomialModel.pullback_str,
    SheafPolynomialStructure.pullback] using paste

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
