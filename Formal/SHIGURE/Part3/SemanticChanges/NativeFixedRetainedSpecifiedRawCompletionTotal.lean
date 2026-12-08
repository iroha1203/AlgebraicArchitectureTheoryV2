import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCompletionRows

/-! # The original specified total category is fully represented in the completion -/

universe u j h x v

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization

section Total

/-- Recover a total arrow by keeping its base map and inverting the row comparison on the fiber map. -/
private def ordinaryTotalPreimage {J : Type j} [Category.{h} J]
    {F G : Jᵒᵖ ⥤ Cat.{v,u}} (α : F ⟶ G)
    (full : ∀ i, (α.app (op i)).toFunctor.FullyFaithful)
    {X Y : TotalCategory F.toPseudoFunctor'}
    (H : (NativeFixedReduct.canonicalOrdinaryMap α).obj X ⟶
      (NativeFixedReduct.canonicalOrdinaryMap α).obj Y) : X ⟶ Y :=
  let cell := Cat.Hom.toNatIso ((NativeFixedReduct.ordinaryChange α).naturality H.base.op.toLoc)
  ⟨H.base, (full X.base).preimage (H.fiber ≫ cell.inv.app Y.fiber)⟩

/-- Full faithfulness on every row gives full faithfulness for the induced map of total categories. -/
private def ordinaryTotalFullyFaithful {J : Type j} [Category.{h} J]
    {F G : Jᵒᵖ ⥤ Cat.{v,u}} (α : F ⟶ G)
    (full : ∀ i, (α.app (op i)).toFunctor.FullyFaithful) :
    (NativeFixedReduct.canonicalOrdinaryMap α).FullyFaithful where
  preimage := ordinaryTotalPreimage α full
  map_preimage {X Y} H := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext
      ((NativeFixedReduct.canonicalOrdinaryMap α).map (ordinaryTotalPreimage α full H)) H rfl ?_
    let cell := Cat.Hom.toNatIso ((NativeFixedReduct.ordinaryChange α).naturality H.base.op.toLoc)
    change (α.app (op X.base)).toFunctor.map
      ((full X.base).preimage (H.fiber ≫ cell.inv.app Y.fiber)) ≫ cell.hom.app Y.fiber =
        H.fiber ≫ eqToHom rfl
    simp only [Functor.FullyFaithful.map_preimage, Category.assoc, Iso.inv_hom_id_app, eqToHom_refl]
    exact (Category.comp_id H.fiber).trans (Category.comp_id H.fiber).symm
  preimage_map {X Y} H := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext
      (ordinaryTotalPreimage α full ((NativeFixedReduct.canonicalOrdinaryMap α).map H)) H rfl ?_
    let cell := Cat.Hom.toNatIso ((NativeFixedReduct.ordinaryChange α).naturality H.base.op.toLoc)
    change (full X.base).preimage (((α.app (op X.base)).toFunctor.map H.fiber ≫
      cell.hom.app Y.fiber) ≫ cell.inv.app Y.fiber) = H.fiber ≫ eqToHom rfl
    simp only [Category.assoc, Iso.hom_inv_id_app, eqToHom_refl]
    calc
      _ = (full X.base).preimage ((α.app (op X.base)).toFunctor.map H.fiber) :=
        congrArg (fun f => (full X.base).preimage f) (Category.comp_id _)
      _ = H.fiber := (full X.base).preimage_map H.fiber
      _ = _ := (Category.comp_id H.fiber).symm

end Total

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)

/-- The original theory arrow and all fixed state maps between the original
endpoints are recovered from the completion, including noninvertible ones. -/
def originalToCompletedTotal_fullyFaithful :
    (originalToCompletedTotal A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw).FullyFaithful :=
  ordinaryTotalFullyFaithful
    (originalToCompletedRows A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw)
    (fun i => originalToCompletedAt_fullyFaithful A U names R raw i)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
