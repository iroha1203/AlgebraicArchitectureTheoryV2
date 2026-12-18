import Formal.SHIGURE.Part5.Transport.ExactExample
import Formal.SHIGURE.Part5.Transport.ExactAdjunction

/-!
# 定理14.5　指定値、導出可能性および共役関手の検査

## Implementation notes

同じ実現の恒等写像を、観測を反転した後に使う場合と元の観測に使う場合とで
比較する。Law については同一の実現で充足する式と矛盾する式を使い、
選択した入力において導出の健全性を適用する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Sample

/-- 反転した表示への標準射は底の反転を持ち上げる。 -/
theorem accepts :
    ∃ f : reading ⟶ (Native.canonical reading flip).target, f.base = flip.hom :=
  ⟨(Native.canonical reading flip).lift.hom,rfl⟩

/-- 元の指定値のまま恒等写像を反転上の射にはできない。 -/
theorem rejects : ¬ ∃ f : reading ⟶ reading, f.base = flip.hom ∧ f.map = 𝟙 reading.obj := by
  rintro ⟨f,hb,hm⟩
  have h := f.square
  rw [hb, hm, CategoryTheory.Functor.map_id, Category.id_comp] at h
  have k := (cancel_epi reading.frame.hom).mp
    ((Category.comp_id reading.frame.hom).trans h)
  have diff := congrArg (fun g => Values.point g ⟨true,true⟩) k
  have he : (⟨true,true⟩ : Base.Point base) = ⟨true,false⟩ := by
    refine Eq.trans ?_ (diff.trans ?_)
    · exact (Base.point_id (a := base) ⟨true,true⟩).symm
    · exact Sigma.ext rfl (heq_of_eq (overId_apply (recode Bool.not) true true))
  have hh : true = false := eq_of_heq (Sigma.mk.inj he).2
  cases hh

/-- 反射律を必須 Law とする同じ実現では矛盾を導出できない。 -/
theorem derivations :
    Nonempty (Derivation presentation.theory (Γ := [some true]) .truth (.atom (.eq .here .here))) ∧
    ¬ Nonempty (Derivation presentation.theory (Γ := [some true]) .truth .falsehood) := by
  refine ⟨⟨Derivation.required (T := presentation.theory) ⟨(),rfl⟩⟩,?_⟩
  rintro ⟨d⟩
  exact d.sound observed sample.model.property
    (Assignment.cons (X := states) (s := some true) true .empty) trivial

/-- 反転で動く実際のファイバーの対象。 -/
def chosen : (Total.projection (fun _ : Unit => ℤ) (native Unit)).Fiber base := ⟨reading,rfl⟩

/-- 随伴同値の往復で元の表示へ戻り、全体圏で二つの標準射の合成を得る。 -/
theorem return_map :
    ((Native.transport flip).unit.app chosen).val =
      ((Native.standardLifts flip).iso chosen).hom ≫
        ((Native.standardLifts flip.symm).iso ((Native.standardLifts flip).obj chosen)).hom :=
  FiberLift.equivalence_unit_app_val _ _ _

end SHIGURE.Transport.Exact.Sample
