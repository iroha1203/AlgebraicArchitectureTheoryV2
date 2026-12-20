import Formal.SHIGURE.Part5.Numbering.NumberAction
import Formal.SHIGURE.Part5.Numbering.NumberOrder

/-!
# 命題D.9・定理16.32　番号付けに対する置換の単純推移性

## Implementation notes

基点上で二つの番号付けを比べ、各番号を最初の番号付けの逆と二番目の番号付けで移す。
この置換が一意であることを示し、重なりのグラフを区別する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)
  (e : Fin n ≃ Fiber x q)

/-- 命題D.9 の番号付けの右作用を基点上に制限したもの。 -/
abbrev act (w : Fiber x (forget q n)) (σ : Equiv.Perm (Fin n)) :=
  push x (forget q n) (rename q n σ) (rename_forget q n σ) w

/-- 命題D.9 の基点上の置換は座標の引き戻しである。 -/
theorem entries_act (w : Fiber x (forget q n)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    entries q n x (act q n x w σ) i = entries q n x w (σ i) := by
  apply Subtype.ext
  change (w.val ≫ rename q n σ) ≫ entry q n i = w.val ≫ entry q n (σ i)
  rw [Category.assoc, rename_entry]

/-- 命題D.9 の基点上の単純推移性の順写像。番号の個数は幾何ファイバーの濃度。 -/
def shifts (w : Fiber x (forget q n)) :
    Equiv.Perm (Fin n) ≃ Fiber x (forget q n) where
  toFun := act q n x w
  invFun v := (orders q n x e v).trans (orders q n x e w).symm
  left_inv σ := by
    apply Equiv.ext
    intro i
    simp only [Equiv.trans_apply]
    apply (orders q n x e w).injective
    rw [Equiv.apply_symm_apply, orders_apply, orders_apply, entries_act]
  right_inv v := by
    apply entries_ext
    intro i
    rw [entries_act, Equiv.trans_apply, ← orders_apply q n x e, Equiv.apply_symm_apply]
    rfl

/-- 命題D.9 の単純推移性の同定が与える射。 -/
theorem shifts_apply (w : Fiber x (forget q n)) (σ : Equiv.Perm (Fin n)) :
    shifts q n x e w σ = act q n x w σ := rfl

end SHIGURE.Diagnostic.Numbering
