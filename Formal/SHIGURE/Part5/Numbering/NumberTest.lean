import Formal.SHIGURE.Part5.Numbering.NumberPoint
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# 命題D.9・定理16.32　一根と空の番号付けに使うファイバー

## Implementation notes

同じ幾何基点に対し恒等被覆と空の有限 étale スキームを比較する。
基点における評価から幾何ファイバーの実際の点を得られることも確かめる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ U)

/-- 命題D.9 の一根の肯定例。恒等射の切断を幾何基点で評価する。 -/
theorem identity_test :
    ∃ s : Section (𝟙 U), pullback.snd x (𝟙 U) (points x (𝟙 U) (evaluate x (𝟙 U) s)) =
      x (IsLocalRing.closedPoint Ω) := by
  refine ⟨⟨𝟙 U, Category.id_comp _⟩, ?_⟩
  rw [points_snd]
  exact congrArg (fun g : Spec (.of Ω) ⟶ U => g (IsLocalRing.closedPoint Ω)) (Category.comp_id x)

omit [IsAlgClosed Ω] in
/-- 命題D.9 の空のファイバーの例。有限 étale 射でも切断は存在しない。 -/
theorem empty_test :
    IsFinite (Scheme.emptyTo U) ∧ Etale (Scheme.emptyTo U) ∧
      IsEmpty (Fiber x (Scheme.emptyTo U)) ∧ ¬ Nonempty (Section (Scheme.emptyTo U)) := by
  have e : IsEmpty (Fiber x (Scheme.emptyTo U)) :=
    ⟨fun y => isEmptyElim (y.val (IsLocalRing.closedPoint Ω))⟩
  exact ⟨inferInstance, inferInstance, e, fun ⟨s⟩ => e.false (evaluate x _ s)⟩

end SHIGURE.Diagnostic.Numbering
