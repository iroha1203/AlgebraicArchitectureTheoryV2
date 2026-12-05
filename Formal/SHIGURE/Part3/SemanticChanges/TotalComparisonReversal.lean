import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonOperations

/-! # Reversal states and the laws of independent total comparisons

Reversal uses the inverse total endpoint, whose state is a round trip followed
by pullback of the original state inverse. Its dependent base cast is retained.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges.TotalComparison

open CategoryTheory

variable {J : Type u} [Category.{v} J] {F : TheorySemantics.{u,v,w,z} J}
  {X₀ X₁ Y₀ Y₁ Z₀ Z₁ W₀ W₁ : TotalCategory F}
  {h : X₀ ⟶ X₁} {h' : Y₀ ⟶ Y₁} {h'' : Z₀ ⟶ Z₁} {h''' : W₀ ⟶ W₁}

/-- Reversal retains the original inverse source theory map. -/
@[simp] theorem symm_sourceTheory (c : TotalComparison F h h') :
    c.symm.val.source.theoryIso.hom = c.val.source.theoryIso.inv :=
  TotalEndpointIso.toIso_inv_base c.val.source

/-- Reversal independently retains the original inverse target theory map. -/
@[simp] theorem symm_targetTheory (c : TotalComparison F h h') :
    c.symm.val.target.theoryIso.hom = c.val.target.theoryIso.inv :=
  TotalEndpointIso.toIso_inv_base c.val.target

/-- The reversed source state is the original total inverse state with its actual cast. -/
theorem symm_sourceState (c : TotalComparison F h h') :
    c.symm.val.source.stateIso.hom =
      ((roundTripIso F c.val.source.theoryIso.symm).inv.app Y₀.fiber ≫
        (F.map c.val.source.theoryIso.inv.op.toLoc).toFunctor.map c.val.source.stateIso.inv) ≫
        eqToHom (by rw [← symm_sourceTheory c]) := by
  change (ofArrowIso c.toArrowIso.symm).val.source.stateIso.hom = _
  rw [ofArrowIso_sourceStateHom]
  exact TotalEndpointIso.toIso_inv_state c.val.source

/-- The reversed target state retains its own round trip and original state inverse. -/
theorem symm_targetState (c : TotalComparison F h h') :
    c.symm.val.target.stateIso.hom =
      ((roundTripIso F c.val.target.theoryIso.symm).inv.app Y₁.fiber ≫
        (F.map c.val.target.theoryIso.inv.op.toLoc).toFunctor.map c.val.target.stateIso.inv) ≫
        eqToHom (by rw [← symm_targetTheory c]) := by
  change (ofArrowIso c.toArrowIso.symm).val.target.stateIso.hom = _
  rw [ofArrowIso_targetStateHom]
  exact TotalEndpointIso.toIso_inv_state c.val.target

/-- The source inverse-state round trip explicitly consists of η, cancellation, and κ. -/
theorem symm_sourceState_explicit (c : TotalComparison F h h') :
    c.symm.val.source.stateIso.hom =
      (((F.mapId ⟨Opposite.op Y₀.base⟩).inv.toNatTrans.app Y₀.fiber ≫
        eqToHom (by
          simp only [← Quiver.Hom.comp_toLoc, ← op_comp,
            c.val.source.theoryIso.inv_hom_id, op_id, Quiver.Hom.id_toLoc]) ≫
        (F.mapComp c.val.source.theoryIso.hom.op.toLoc
          c.val.source.theoryIso.inv.op.toLoc).hom.toNatTrans.app Y₀.fiber) ≫
        (F.map c.val.source.theoryIso.inv.op.toLoc).toFunctor.map c.val.source.stateIso.inv) ≫
        eqToHom (by rw [← symm_sourceTheory c]) := by
  rw [symm_sourceState, roundTripIso_inv_app]
  rfl

/-- The target inverse-state round trip explicitly retains its actual η and κ. -/
theorem symm_targetState_explicit (c : TotalComparison F h h') :
    c.symm.val.target.stateIso.hom =
      (((F.mapId ⟨Opposite.op Y₁.base⟩).inv.toNatTrans.app Y₁.fiber ≫
        eqToHom (by
          simp only [← Quiver.Hom.comp_toLoc, ← op_comp,
            c.val.target.theoryIso.inv_hom_id, op_id, Quiver.Hom.id_toLoc]) ≫
        (F.mapComp c.val.target.theoryIso.hom.op.toLoc
          c.val.target.theoryIso.inv.op.toLoc).hom.toNatTrans.app Y₁.fiber) ≫
        (F.map c.val.target.theoryIso.inv.op.toLoc).toFunctor.map c.val.target.stateIso.inv) ≫
        eqToHom (by rw [← symm_targetTheory c]) := by
  rw [symm_targetState, roundTripIso_inv_app]
  rfl

/-- Left identity holds for the entire independent comparison datum. -/
@[simp] theorem refl_trans (c : TotalComparison F h h') : (refl F h).trans c = c := by
  apply (totalComparisonArrowIsoEquiv F h h').injective
  change ((refl F h).trans c).toArrowIso = c.toArrowIso
  rw [toArrowIso_trans, toArrowIso_refl, Iso.refl_trans]

/-- Right identity holds for the entire independent comparison datum. -/
@[simp] theorem trans_refl (c : TotalComparison F h h') : c.trans (refl F h') = c := by
  apply (totalComparisonArrowIsoEquiv F h h').injective
  change (c.trans (refl F h')).toArrowIso = c.toArrowIso
  rw [toArrowIso_trans, toArrowIso_refl, Iso.trans_refl]

/-- Raw composition is associative on all four independent isomorphisms. -/
theorem trans_assoc (c : TotalComparison F h h') (d : TotalComparison F h' h'')
    (e : TotalComparison F h'' h''') : (c.trans d).trans e = c.trans (d.trans e) := by
  apply (totalComparisonArrowIsoEquiv F h h''').injective
  change ((c.trans d).trans e).toArrowIso = (c.trans (d.trans e)).toArrowIso
  simp only [toArrowIso_trans, Iso.trans_assoc]

/-- Reversal is involutive on the whole independent input. -/
@[simp] theorem symm_symm (c : TotalComparison F h h') : c.symm.symm = c := by
  apply (totalComparisonArrowIsoEquiv F h h').injective
  change c.symm.symm.toArrowIso = c.toArrowIso
  simp only [toArrowIso_symm, Iso.symm_symm_eq]

/-- Composing with the reversed datum recovers the raw source identity. -/
@[simp] theorem trans_symm (c : TotalComparison F h h') : c.trans c.symm = refl F h := by
  apply (totalComparisonArrowIsoEquiv F h h).injective
  change (c.trans c.symm).toArrowIso = (refl F h).toArrowIso
  simp only [toArrowIso_trans, toArrowIso_symm, toArrowIso_refl, Iso.self_symm_id]

/-- Reversal followed by the original datum recovers the raw target identity. -/
@[simp] theorem symm_trans (c : TotalComparison F h h') : c.symm.trans c = refl F h' := by
  apply (totalComparisonArrowIsoEquiv F h' h').injective
  change (c.symm.trans c).toArrowIso = (refl F h').toArrowIso
  simp only [toArrowIso_trans, toArrowIso_symm, toArrowIso_refl, Iso.symm_self_id]

end SHIGURE.SemanticChanges.TotalComparison
