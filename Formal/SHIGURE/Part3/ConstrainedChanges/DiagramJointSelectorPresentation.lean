import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-! # Pullback of the original selector along a presentation equivalence -/

universe c₀ c₁ c₂ c₃ h₀ h₁ h₂ h₃
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory CategoryTheory.Limits

section JointGeneralEvaluationPresentation
variable {S : Type c₀} [Category.{h₀} S] {C : Type c₁} [Category.{h₁} C]
  {E : Type c₂} [Category.{h₂} E] {W : Type c₃} [Category.{h₃} W]
  (e : S ≌ C) (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- The inverse presentation compares evaluation through the actual original counit. -/
private def jointEvaluationCounitIso :
    e.inverse ⋙ (e.functor ⋙ evaluation) ≅ evaluation ⋙ 𝟭 E :=
  NatIso.ofComponents (fun x => evaluation.mapIso (e.counitIso.app x)) (by
    intro x y f
    change evaluation.map ((e.inverse ⋙ e.functor).map f) ≫
        evaluation.map (e.counitIso.hom.app y) =
      evaluation.map (e.counitIso.hom.app x) ≫ evaluation.map f
    rw [← evaluation.map_comp, ← evaluation.map_comp]
    exact congrArg evaluation.map (e.counitIso.hom.naturality f))

/-- An arbitrary selector is pulled back along the same endpoint equivalence, preserving its actual witness object and comparison. -/
def nativeJointEvaluatedPresentation :
    CategoricalPullback (e.functor ⋙ evaluation) selector ≌
      CategoricalPullback evaluation selector where
  functor := pullbackMap e.functor (𝟭 _) (𝟭 _) (Iso.refl _) (Iso.refl _)
  inverse := pullbackMap e.inverse (𝟭 _) (𝟭 _)
    (jointEvaluationCounitIso e evaluation) (Iso.refl _)
  unitIso := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (e.unitIso.app x.fst) (Iso.refl _) (by
      simp [pullbackMap, jointEvaluationCounitIso]
      rw [← Category.assoc, ← evaluation.map_comp, e.functor_unit_comp,
        evaluation.map_id, Category.id_comp]))
    (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · exact e.unitIso.hom.naturality f.fst
      · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
        simp)
  counitIso := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (e.counitIso.app x.fst) (Iso.refl _) (by
      simp [pullbackMap, jointEvaluationCounitIso]))
    (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · exact e.counitIso.hom.naturality f.fst
      · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
        simp)
  functor_unitIso_comp := by
    intro x
    apply CategoricalPullback.hom_ext
    · exact e.functor_unit_comp x.fst
    · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      simp

end JointGeneralEvaluationPresentation

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
