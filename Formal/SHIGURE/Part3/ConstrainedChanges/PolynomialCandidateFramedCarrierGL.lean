import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFrames

/-!
# Full GL readout of original carrier isomorphisms in actual frames

## Implementation notes

Read actual isomorphisms between two specified frames over the same affine ring. Store both
arrow matrices using the general linear group, so their two inverse formulas are automatic.
Matrices of only the forward arrow would require keeping invertibility and its inverse as
separate data.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateComparisonFrames

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open RealizationFamilies.Quotient PolynomialCandidatePointPairwise.RawPairwiseGL

variable {X : Scheme.{u}} {m : ℕ} {M N : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ M) (b : Marked.freeModuleSheaf X m ≅ N)

/-- Read and reconstruct the whole isomorphism in two independent original
frames. Its full GL includes the original inverse matrix. -/
noncomputable def framedCarrierIsoEquiv :
    (M ≅ N) ≃ Matrix.GeneralLinearGroup (Fin m) Γ(X, ⊤) where
  toFun c := freeSheafAutomorphismMulEquiv X m (a ≪≫ c ≪≫ b.symm)
  invFun := frameGL a b
  left_inv c := by
    let E := freeSheafAutomorphismMulEquiv X m
    change a.symm ≪≫ E.symm (E (a ≪≫ c ≪≫ b.symm)) ≪≫ b = c
    rw [E.symm_apply_apply]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  right_inv G := by
    let E := freeSheafAutomorphismMulEquiv X m
    calc
      E (a ≪≫ (a.symm ≪≫ E.symm G ≪≫ b) ≪≫ b.symm) = E (E.symm G) := by
        apply congrArg E
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
          Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
      _ = G := E.apply_symm_apply G

/-- Pull back the actual fixed or transition isomorphism and both frames.
The resulting full GL is its original coefficient pullback. -/
theorem framedCarrierIsoEquiv_pullback {Y : Scheme.{u}} (f : Y ⟶ X) (c : M ≅ N) :
    framedCarrierIsoEquiv (pullFreeFrame f a) (pullFreeFrame f b) ((Scheme.Modules.pullback f).mapIso c) =
      Matrix.GeneralLinearGroup.map f.appTop.hom (framedCarrierIsoEquiv a b c) := by
  let E := framedCarrierIsoEquiv (pullFreeFrame f a) (pullFreeFrame f b)
  let G := framedCarrierIsoEquiv a b c
  have reads : frameGL a b G = c := (framedCarrierIsoEquiv a b).symm_apply_apply c
  apply E.symm.injective
  rw [E.symm_apply_apply]
  apply Iso.ext
  change (Scheme.Modules.pullback f).map c.hom =
    (frameGL (pullFreeFrame f a) (pullFreeFrame f b) (Matrix.GeneralLinearGroup.map f.appTop.hom G)).hom
  exact (congrArg (fun i : M ≅ N => (Scheme.Modules.pullback f).map i.hom) reads).symm.trans
    (frameGL_pullback f a b G)

/-- Applying the same actual comparison to both target frames does not
change normalized coordinates. -/
theorem framedCarrierIsoEquiv_postcomp {W : X.Modules} (v : N ≅ W) (c : M ≅ N) :
    framedCarrierIsoEquiv a (b ≪≫ v) (c ≪≫ v) = framedCarrierIsoEquiv a b c := by
  let E := freeSheafAutomorphismMulEquiv X m
  change E (a ≪≫ (c ≪≫ v) ≪≫ (b ≪≫ v).symm) = E (a ≪≫ c ≪≫ b.symm)
  apply congrArg E
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- Composing actual framed isomorphisms multiplies the later matrix
on the left, with the same intermediate frame. -/
theorem framedCarrierIsoEquiv_comp {W : X.Modules} (c : Marked.freeModuleSheaf X m ≅ W)
    (g : M ≅ N) (h : N ≅ W) :
    framedCarrierIsoEquiv b c h * framedCarrierIsoEquiv a b g =
      framedCarrierIsoEquiv a c (g ≪≫ h) := by
  let E := freeSheafAutomorphismMulEquiv X m
  change E (b ≪≫ h ≪≫ c.symm) * E (a ≪≫ g ≪≫ b.symm) = E (a ≪≫ (g ≪≫ h) ≪≫ c.symm)
  rw [← map_mul]
  apply congrArg E
  rw [Aut.Aut_mul_def]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

end SHIGURE.ConstrainedChanges.PolynomialCandidateComparisonFrames
