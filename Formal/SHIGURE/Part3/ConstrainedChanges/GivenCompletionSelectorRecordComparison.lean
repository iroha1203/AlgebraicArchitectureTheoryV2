import Formal.SHIGURE.Part3.ConstrainedChanges.GivenCompletionSelectorShapePresentation

/-! # Lift an original record comparison to the actual strict selector displays -/

universe j hj k hk a ha c hc v hv w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits NativeDecoratedTransport

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A)
  {records₀ records₁ : C ⥤ DiagramCompletion ι fixed}

private abbrev strictInclusion := (IsStrictDiagramCompletion ι fixed).ι

private def changeGivenCompletionDisplay (comparison : records₀ ≅ records₁) :
    GivenCompletionStrictDisplay ι fixed records₀ ⥤
      GivenCompletionStrictDisplay ι fixed records₁ :=
  pullbackMap (𝟭 C) (𝟭 (DiagramCompletion ι fixed))
    (𝟭 (StrictDiagramCompletion ι fixed))
    (Functor.leftUnitor records₁ ≪≫ comparison.symm ≪≫ (Functor.rightUnitor records₀).symm)
    (Iso.refl (strictInclusion ι fixed))

variable {E : Type v} [Category.{hv} E] {W : Type w} [Category.{hw} W]
    (evaluation : C ⥤ E) (selector : W ⥤ E)

abbrev givenCompletionSelectorDisplay (records : C ⥤ DiagramCompletion ι fixed) :=
  CategoricalPullback (CategoricalPullback.π₁ records (strictInclusion ι fixed) ⋙ evaluation) selector

/-- Lift the given comparison on actual completions through both pullbacks,
keeping the original H-record, strict completion, and the selector witness. -/
def givenCompletionSelectorRecordComparison (comparison : records₀ ≅ records₁) :
    givenCompletionSelectorDisplay ι fixed evaluation selector records₀ ⥤
      givenCompletionSelectorDisplay ι fixed evaluation selector records₁ :=
  let changeDisplay := changeGivenCompletionDisplay ι fixed comparison
  pullbackMap changeDisplay (𝟭 E) (𝟭 W)
    (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro _ _ gamma
      change evaluation.map gamma.fst ≫ 𝟙 _ = 𝟙 _ ≫ evaluation.map gamma.fst
      rw [Category.comp_id, Category.id_comp])) (Iso.refl selector)

/-- The actual comparison inserts the original completion comparison in the
strict display's gluing, including the originally supplied identification. -/
theorem givenCompletionSelectorRecordComparison_gluing (comparison : records₀ ≅ records₁)
    (x : givenCompletionSelectorDisplay ι fixed evaluation selector records₀) :
    ((givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison).obj x).fst.iso =
      ((Functor.leftUnitor records₁ ≪≫ comparison.symm ≪≫ (Functor.rightUnitor records₀).symm).app
        x.fst.fst) ≪≫ (𝟭 (DiagramCompletion ι fixed)).mapIso x.fst.iso ≪≫
        ((Iso.refl (strictInclusion ι fixed)).app x.fst.snd).symm := rfl

/-- The original admitted record and witness are literally retained under the comparison. -/
theorem givenCompletionSelectorRecordComparison_record_witness (comparison : records₀ ≅ records₁)
    (x : givenCompletionSelectorDisplay ι fixed evaluation selector records₀) :
    let y := (givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison).obj x
    y.fst.fst = x.fst.fst ∧ y.snd = x.snd := ⟨rfl, rfl⟩

/-- The same comparison keeps both original arrow projections. -/
theorem givenCompletionSelectorRecordComparison_map (comparison : records₀ ≅ records₁)
    {x y : givenCompletionSelectorDisplay ι fixed evaluation selector records₀} (gamma : x ⟶ y) :
    let image := (givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison).map gamma
    image.fst.fst = gamma.fst.fst ∧ image.snd = gamma.snd := ⟨rfl, rfl⟩

/-- The completion comparison preserves the entire evaluation into the
original pullback, with identity on the original record and selector. -/
def givenCompletionSelectorRecordComparison_evaluation (comparison : records₀ ≅ records₁)
    (hinj : Function.Injective ι.obj) :
    givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison ⋙
        (givenCompletionSelectorStrictification ι fixed records₁ hinj evaluation selector).functor ≅
      (givenCompletionSelectorStrictification ι fixed records₀ hinj evaluation selector).functor :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    simp [givenCompletionSelectorRecordComparison, givenCompletionSelectorStrictification,
      nativeJointEvaluatedPresentation, pullbackMap])) (by
    intro x y gamma
    apply CategoricalPullback.hom_ext
    · change gamma.fst.fst ≫ 𝟙 _ = 𝟙 _ ≫ gamma.fst.fst
      rw [Category.comp_id, Category.id_comp]
    · change gamma.snd ≫ 𝟙 _ = 𝟙 _ ≫ gamma.snd
      rw [Category.comp_id, Category.id_comp])

/-- Restoring then applying the genuine completion comparison agrees with
restoring the other original completion, by the two actual counits. -/
def givenCompletionSelectorRecordComparison_restoration (comparison : records₀ ≅ records₁)
    (hinj : Function.Injective ι.obj) :
    (givenCompletionSelectorStrictification ι fixed records₀ hinj evaluation selector).inverse ⋙
        givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison ≅
      (givenCompletionSelectorStrictification ι fixed records₁ hinj evaluation selector).inverse :=
  let source := givenCompletionSelectorStrictification ι fixed records₀ hinj evaluation selector
  let target := givenCompletionSelectorStrictification ι fixed records₁ hinj evaluation selector
  let lift := givenCompletionSelectorRecordComparison ι fixed evaluation selector comparison
  (target.fullyFaithfulFunctor.whiskeringRight _).preimageIso
    (Functor.associator source.inverse lift target.functor ≪≫
      Functor.isoWhiskerLeft source.inverse
        (givenCompletionSelectorRecordComparison_evaluation ι fixed evaluation selector comparison hinj) ≪≫
      source.counitIso ≪≫ target.counitIso.symm)

end SHIGURE.ConstrainedChanges
end
