import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedMarkFrame

/-! # Fixed frame comparisons under iterated geometric pullback -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open RealizationFamilies PolynomialCandidatePointOverlap

/-- Iterated pullback of a given frame uses the prescribed composition iso
between the actual pullback modules. -/
theorem pullFreeFrame_composition {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {q : Z ⟶ X} (eq : g ≫ f = q) {m : ℕ} {A : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ A) :
    pullFreeFrame g (pullFreeFrame f a) ≪≫ moduleCompositionIso f g q eq A =
      pullFreeFrame q a := by
  cases eq
  apply Iso.ext
  have natural :
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map a.hom) ≫
          (Scheme.Modules.pullbackComp g f).hom.app A =
        (Scheme.Modules.pullbackComp g f).hom.app (Marked.freeModuleSheaf X m) ≫
          (Scheme.Modules.pullback (g ≫ f)).map a.hom :=
    (Scheme.Modules.pullbackComp g f).hom.naturality a.hom
  change (pullFreeFrame g (pullFreeFrame f a)).hom ≫
      ((Scheme.Modules.pullbackComp g f).hom.app A ≫ 𝟙 _) = _
  simp only [pullFreeFrame, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, Category.comp_id]
  refine (congrArg (fun t => (freeModuleSheafPullbackIso g m).inv ≫
    (Scheme.Modules.pullback g).map (freeModuleSheafPullbackIso f m).inv ≫ t) natural).trans ?_
  simpa only [Category.assoc] using congrArg
    (fun t => t ≫ (Scheme.Modules.pullback (g ≫ f)).map a.hom)
    (freeModuleSheafPullbackIso_inv_comp f g m)

/-- An identity transition in the two original frames pulls back to the
same identity between their actual transported frames. -/
private theorem pullIdentityFrameTransition {X₁ X₂ Y Z : Scheme.{u}}
    (p : Y ⟶ X₁) (q : Y ⟶ X₂) (g : Z ⟶ Y)
    (gp : Z ⟶ X₁) (gq : Z ⟶ X₂) (hp : g ≫ p = gp) (hq : g ≫ q = gq)
    {m : ℕ} {A : X₁.Modules} {B : X₂.Modules}
    (a : Marked.freeModuleSheaf X₁ m ≅ A) (b : Marked.freeModuleSheaf X₂ m ≅ B) :
    (moduleCompositionIso p g gp hp A).inv ≫
      (Scheme.Modules.pullback g).map ((pullFreeFrame p a).inv ≫ (pullFreeFrame q b).hom) ≫
      (moduleCompositionIso q g gq hq B).hom =
      (pullFreeFrame gp a).inv ≫ (pullFreeFrame gq b).hom := by
  let ac := moduleCompositionIso p g gp hp A
  let bc := moduleCompositionIso q g gq hq B
  let af := pullFreeFrame g (pullFreeFrame p a)
  let bf := pullFreeFrame g (pullFreeFrame q b)
  calc
    _ = (af ≪≫ ac).inv ≫ (bf ≪≫ bc).hom := by
      simp only [ac, bc, af, bf, pullFreeFrame, Iso.trans_hom, Iso.trans_inv,
        Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv,
        Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := congrArg₂
      (fun (left : Marked.freeModuleSheaf Z m ≅ (Scheme.Modules.pullback gp).obj A)
        (right : Marked.freeModuleSheaf Z m ≅ (Scheme.Modules.pullback gq).obj B) =>
          left.inv ≫ right.hom)
      (pullFreeFrame_composition p g hp a) (pullFreeFrame_composition q g hq b)

/-- An identity geometric frame transition stays an identity on the specified
test, using exactly the pullback comparisons in the carrier transition. -/
theorem testFrameTransition_of_geometric {X₁ X₂ Y Z : Scheme.{u}}
    (p : Y ⟶ X₁) (q : Y ⟶ X₂) (g : Z ⟶ Y)
    (gp : Z ⟶ X₁) (gq : Z ⟶ X₂) (hp : g ≫ p = gp) (hq : g ≫ q = gq)
    {m : ℕ} {A : X₁.Modules} {B : X₂.Modules}
    (a : Marked.freeModuleSheaf X₁ m ≅ A) (b : Marked.freeModuleSheaf X₂ m ≅ B)
    (H : (Scheme.Modules.pullback p).obj A ⟶ (Scheme.Modules.pullback q).obj B)
    (K : (Scheme.Modules.pullback gp).obj A ⟶ (Scheme.Modules.pullback gq).obj B)
    (test : K = ((Scheme.Modules.pullbackComp g p ≪≫ Scheme.Modules.pullbackCongr hp).app A).inv ≫
      (Scheme.Modules.pullback g).map H ≫
      ((Scheme.Modules.pullbackComp g q ≪≫ Scheme.Modules.pullbackCongr hq).app B).hom)
    (geometric : H = (pullFreeFrame p a).inv ≫ (pullFreeFrame q b).hom) :
    K = (pullFreeFrame gp a).inv ≫ (pullFreeFrame gq b).hom := by
  let left := moduleCompositionIso p g gp hp A
  let right := moduleCompositionIso q g gq hq B
  have compared : K = left.inv ≫ (Scheme.Modules.pullback g).map H ≫ right.hom := test
  exact compared.trans ((congrArg
    (fun f => left.inv ≫ (Scheme.Modules.pullback g).map f ≫ right.hom) geometric).trans
    (pullIdentityFrameTransition p q g gp gq hp hq a b))

/-- The carrier hom of a unit basis component is literally the free-sheaf
identity, regardless of the other components of the basis family. -/
theorem basisComponent_hom_one {X : Scheme.{u}} {σ : Type u} (m : σ → ℕ)
    (G : PolynomialBasisFamily Γ(X, ⊤) m) (s : σ) (h : G s = 1) :
    (polynomialBasisSheafAutomorphismMulEquiv X m G s).hom = 𝟙 (Marked.freeModuleSheaf X (m s)) := by
  change ((RealizationFamilies.Quotient.freeSheafAutomorphismMulEquiv X (m s)).symm (G s)).hom = _
  rw [h, map_one]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
