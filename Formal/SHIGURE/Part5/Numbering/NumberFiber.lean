import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# 命題D.9・定理16.32　基点上の根とファイバーの切断

## Implementation notes

基点の上の根を射として扱う。台空間で同じ点を指す二つの幾何点でも剰余体の写像は
異なりうるため、ファイバーに移した後にだけ台空間の点と比較する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T Z : Scheme.{u}} (x : T ⟶ U) (q : R ⟶ U)

/-- 命題D.9 の基点上の根。引き戻した根スキームの点とは後で同定する。 -/
abbrev Fiber := {p : T ⟶ R // p ≫ q = x}

/-- 命題D.9 の大域的な選択。厚みを除いた有限 étale スキームの切断に使う。 -/
abbrev Section := Fiber (𝟙 U) q

/-- 命題D.9 の大域的な選択を基点で評価する。 -/
def evaluate (s : Section q) : Fiber x q :=
  ⟨x ≫ s.val, by rw [Category.assoc, s.property, Category.comp_id]⟩

/-- 命題D.9 の射の合成で得るファイバー間の写像。 -/
def push {p : Z ⟶ U} (i : R ⟶ Z) (w : i ≫ p = q) (y : Fiber x q) : Fiber x p :=
  ⟨y.val ≫ i, by rw [Category.assoc, w, y.property]⟩

/-- 命題D.9 の基点評価の台となる射は切断との合成である。 -/
theorem evaluate_val (s : Section q) : (evaluate x q s).val = x ≫ s.val := rfl

/-- 命題D.9 のファイバー間の写像を構造射に戻す公式。 -/
theorem push_val {p : Z ⟶ U} (i : R ⟶ Z) (w : i ≫ p = q) (y : Fiber x q) :
    (push x q i w y).val = y.val ≫ i := rfl

/-- 命題D.9 のファイバーの点と基底変更後の切断の対応。 -/
def fiberEquiv : Fiber x q ≃ Section (pullback.fst x q) where
  toFun y := ⟨pullback.lift (𝟙 _) y.val (by rw [Category.id_comp, y.property]),
    pullback.lift_fst _ _ _⟩
  invFun s := ⟨s.val ≫ pullback.snd x q, by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, s.property, Category.id_comp]⟩
  left_inv y := Subtype.ext (pullback.lift_snd _ _ _)
  right_inv s := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans s.property.symm
    · exact pullback.lift_snd _ _ _

/-- 命題D.9 のファイバーから根スキームへの射影による復元。 -/
theorem fiberEquiv_snd (y : Fiber x q) :
    (fiberEquiv x q y).val ≫ pullback.snd x q = y.val := pullback.lift_snd _ _ _

end SHIGURE.Diagnostic.Numbering
