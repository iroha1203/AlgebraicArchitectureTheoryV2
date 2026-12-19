import Formal.SHIGURE.Part5.Arithmetic.ScopedTransport
import Formal.SHIGURE.Part5.Arithmetic.ScopedDifferential

/-!
# 構成16.28　経路和と低次微分の行表示

## Implementation notes

経路は末尾に辺を付加する再帰で扱い、行列積は経路合成と同じ順で使う。固定辺や禁止辺で零になる条件を落とさずに微分を評価するため、入力には許可複体の元を使う。
-/

open CategoryTheory Module Quiver
open scoped Matrix
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
open SHIGURE.Exhaustion
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (H : Frame K R) (r : V → ℕ) (b : ∀ x, Basis (Fin (r x)) ℤ (R.A x))
  {x y : V}

/-- 構成16.28 の経路和。式 (11.3) と同じ向きに末尾の辺を追加する。 -/
def pathSum (h : R.C1) {x : V} : ∀ {y : V}, Path x y → (Fin (r y) → ℤ)
  | _, .nil => 0
  | y, .cons a e => rhoMatrix H r b e.toPath *ᵥ pathSum h a + (b y).equivFun (h ⟨_, _, e⟩)

/-- 構成16.28 の整数行列による経路和を第11章の実際の補正に戻す。 -/
theorem pathSum_eq (h : R.C1) (a : Path x y) :
    pathSum H r b h a = (b y).equivFun (R.T h a) := by
  induction a with
  | nil => rw [pathSum, Selection.T_nil, map_zero]
  | @cons y z a e ih =>
    rw [pathSum, ih, rhoMatrix_mulVec, ← map_add]
    exact congrArg (b z).equivFun
      ((congrArg (_ + ·) (R.T_edge h e).symm).trans (R.T_comp h a e.toPath).symm)

variable (L : Layout K) (S : Set L.Candidate)

/-- 構成16.28 での零次微分の辺成分。終点と始点からの輸送の差を取る。 -/
theorem vertex_row (v : (complex L H S).X 0) (d : Edge V) :
    (b d.2.1).equivFun ((edges L H S (((complex L H S).d 0 1).hom v)).val d) =
      (b d.2.1).equivFun ((vertices L H S v).val d.2.1) -
        rhoMatrix H r b d.2.2.toPath *ᵥ (b d.1).equivFun ((vertices L H S v).val d.1) := by
  rw [d0_apply, Layout.d0_val, Selection.d0_edge, map_sub, rhoMatrix_mulVec]
  rfl

/-- 構成16.28 での一次微分の面成分。左右の経路和を同じ終点で引く。 -/
theorem edge_row (h : (complex L H S).X 1) (f : K.F) :
    (b (K.tgt f)).equivFun ((faces L H S (((complex L H S).d 1 2).hom h)).val f) =
      pathSum H r b (edges L H S h).val (K.left f) -
        pathSum H r b (edges L H S h).val (K.right f) := by
  rw [d1_apply, Layout.d1_val, Selection.d1_face, map_sub, pathSum_eq, pathSum_eq]

end SHIGURE.Ariadne.Integral
