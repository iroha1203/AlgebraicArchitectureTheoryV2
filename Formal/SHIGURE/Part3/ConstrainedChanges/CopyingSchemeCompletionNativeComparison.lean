import Formal.SHIGURE.Part3.ConstrainedChanges.CopyingSchemeCompletionNativeDiagram

/-! # The original noninvertible H and nonidentity whole Copying comparison -/

universe i hi a ha c hc x hx
noncomputable section
namespace SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open PrimitiveDiagramCoefficientContextExamples
open scoped CategoryTheory.Pseudofunctor.StrongTrans

private theorem mapNoninvertible
    {C : Type c} [Category.{hc} C] {A : Type x} [Category.{hx} A]
    (F : C ⥤ A) (fullyFaithful : F.FullyFaithful) {X Y : C}
    (f : X ⟶ Y) (noninvertible : ¬ IsIso f) : ¬ IsIso (F.map f) := by
  intro h
  letI := h
  let reflects := fullyFaithful.reflectsIsomorphisms
  exact noninvertible (reflects.reflects f)

private theorem mapNonidentity
    {C : Type c} [Category.{hc} C] {A : Type x} [Category.{hx} A]
    (F : C ⥤ A) (fullyFaithful : F.FullyFaithful) {X : C}
    (f : X ⟶ X) (nonidentity : f ≠ 𝟙 X) : F.map f ≠ 𝟙 (F.obj X) := by
  intro same
  exact nonidentity (fullyFaithful.map_injective (same.trans (F.map_id X).symm))

private theorem fiberMap_isIso
    {I : Type i} [Category.{hi} I] (F : TheorySemantics.{i,hi,a,ha} I)
    (t : I) {X Y : F.obj ⟨op t⟩} (f : X ⟶ Y)
    (h : IsIso ((Pseudofunctor.CoGrothendieck.ι F t).map f)) : IsIso f := by
  letI := h
  let e := asIso ((Pseudofunctor.CoGrothendieck.ι F t).map f)
  let state := (TotalEndpointIso.ofIso (F := F) e).stateIso
  let unit := (Cat.Hom.toNatIso (F.mapId ⟨op t⟩)).app Y
  have same : state.hom = f ≫ unit.inv := TotalEndpointIso.ofIso_stateIso_hom e
  letI : IsIso (f ≫ unit.inv) := same ▸ (inferInstanceAs (IsIso state.hom))
  exact IsIso.of_isIso_comp_right f unit.inv

private theorem fiberMap_injective
    {I : Type i} [Category.{hi} I] (F : TheorySemantics.{i,hi,a,ha} I)
    (t : I) {X Y : F.obj ⟨op t⟩} {f g : X ⟶ Y}
    (h : (Pseudofunctor.CoGrothendieck.ι F t).map f =
      (Pseudofunctor.CoGrothendieck.ι F t).map g) : f = g := by
  let unit := (Cat.Hom.toNatIso (F.mapId ⟨op t⟩)).app Y
  obtain ⟨_, state⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp h
  have same : f ≫ unit.inv = g ≫ unit.inv := by
    simpa only [Pseudofunctor.CoGrothendieck.ι, eqToHom_refl, Category.comp_id,
      ← Cat.Hom.toNatIso_inv, unit] using state
  exact (cancel_mono unit.inv).mp same

private def copiedFaithful := SHIGURE.Copying.constantCopyingModelFullyFaithful
  CopyingBooleanRelationContext.oldTheory ℤ

/-- The actual copied state collapse has no inverse in its original state category. -/
theorem copyingCollapse_noninvertible : ¬ IsIso copyingCollapse :=
  mapNoninvertible nativeCopied copiedFaithful CopyingBooleanRelationContext.nativeCollapse
    CopyingBooleanRelationContext.nativeCollapse_noninvertible

private theorem originalH_noninvertible : ¬ IsIso originalH := by
  intro h
  exact copyingCollapse_noninvertible
    (fiberMap_isIso sourceSemantics (Discrete.mk ()) copyingCollapse h)

/-- The original primitive reader retains the entire noninvertible H. -/
theorem originalPrimitiveEdge_noninvertible :
    ¬ IsIso (primitive.val.diagram.edge WalkingParallelPairHom.left) :=
  originalH_noninvertible

private theorem mappedCollapseSquare
    {C : Type c} [Category.{hc} C] {A : Type x} [Category.{hx} A]
    (F : C ⥤ A) {X : C} (H : X ⟶ X) (e : X ≅ X) (comm : e.hom ≫ H = H) :
    F.map H ≫ (Iso.refl (F.obj X)).hom = (F.mapIso e).hom ≫ F.map H := by
  change F.map H ≫ 𝟙 _ = F.map e.hom ≫ F.map H
  rw [Category.comp_id, ← F.map_comp, comm]

private def mappedParallelPairComparison
    {C : Type c} [Category.{hc} C] {A : Type x} [Category.{hx} A]
    (F : C ⥤ A) {X : C} (H : X ⟶ X) (e : X ≅ X) (comm : e.hom ≫ H = H) :
    parallelPair (F.map H) (F.map H) ≅ parallelPair (F.map H) (F.map H) :=
  parallelPairIso (F.map H) (F.map H) (F.map H) (F.map H)
    (F.mapIso e) (Iso.refl (F.obj X)) (mappedCollapseSquare F H e comm)
    (mappedCollapseSquare F H e comm)

private abbrev originalMeaning := nativeCopied ⋙ originalFiber

/-- The independent original comparison flips the source and fixes the target. -/
def originalDiagramFlip : diagram ≅ diagram :=
  mappedParallelPairComparison originalMeaning CopyingBooleanRelationContext.nativeCollapse
    CopyingBooleanRelationContext.nativeFlip CopyingBooleanRelationContext.nativeFlip_collapse

private abbrev changeFixedMark
    {J : Type c} [Category.{hc} J] {A : Type x} [Category.{hx} A]
    (D : J ⥤ A) (β : D ≅ D) : DiagramCompletion (𝟭 J) D :=
  diagramCompletionObj (𝟭 J) D D
    (Functor.isoWhiskerLeft (𝟭 J) β.symm ≪≫ Functor.leftUnitor D)

private def compareFixedMark
    {J : Type c} [Category.{hc} J] {A : Type x} [Category.{hx} A]
    (D : J ⥤ A) (β : D ≅ D) :
    diagramCompletionObj (𝟭 J) D D (Functor.leftUnitor D) ⟶ changeFixedMark D β :=
  endpointFiberHom (diagramRestriction (𝟭 J)) (Core.mk D) (Core.isoMk β).hom (by
    apply Core.hom_ext
    apply NatTrans.ext
    funext j
    change β.hom.app j ≫ (β.inv.app j ≫ 𝟙 _) = 𝟙 _
    calc
      β.hom.app j ≫ (β.inv.app j ≫ 𝟙 _) = β.hom.app j ≫ β.inv.app j :=
        congrArg (fun f => β.hom.app j ≫ f) (Category.comp_id _)
      _ = 𝟙 _ := (β.app j).hom_inv_id)

/-- The second original fixed identification uses the inverse of the same comparison. -/
def flippedCompletion : DiagramCompletion (𝟭 WalkingParallelPair) diagram :=
  changeFixedMark diagram originalDiagramFlip

/-- The original whole Γ preserves both full specified fixed identifications. -/
def originalComparison : completion ⟶ flippedCompletion :=
  compareFixedMark diagram originalDiagramFlip

private theorem sourceFlip_nonidentity :
    originalMeaning.map CopyingBooleanRelationContext.nativeFlip.hom ≠ 𝟙 vertex := by
  intro h
  have mapped :
      originalFiber.map (nativeCopied.map CopyingBooleanRelationContext.nativeFlip.hom) =
        originalFiber.map (𝟙 copyingModel) :=
    h.trans (originalFiber.map_id copyingModel).symm
  exact mapNonidentity nativeCopied copiedFaithful CopyingBooleanRelationContext.nativeFlip.hom
    CopyingBooleanRelationContext.nativeFlip_nonidentity
    (fiberMap_injective sourceSemantics (Discrete.mk ()) mapped)

/-- Read the nonidentity source component of the original whole comparison. -/
theorem originalComparison_nonidentity : originalComparison.fst.iso.hom ≠ 𝟙 diagram := by
  intro h
  have sourceComponent : originalMeaning.map CopyingBooleanRelationContext.nativeFlip.hom = 𝟙 vertex :=
    congrArg (fun f : diagram ⟶ diagram => f.app WalkingParallelPair.zero) h
  exact sourceFlip_nonidentity sourceComponent

end SHIGURE.ConstrainedChanges.CopyingSchemeCompletionFixture
end
