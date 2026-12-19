import Formal.SHIGURE.Part5.Operations.Mismatch
import Formal.SHIGURE.Part5.Operations.PrimitiveEquiv
import Formal.SHIGURE.Part5.Diagnostics.LawFamily

/-!
# 構成16.12　可視座標での読取射

## Implementation notes

頂点と辺を独立に制限して整数値を診断係数に移す。本文の有理係数に加え、系16.16a の実係数にも同じ式を使う。
-/

open CategoryTheory
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R)
  (Λ : Type r) [CommRing Λ]

/-- 構成16.12 の可視頂点での読取射。原始関係にはラベル保存だけを要求する。 -/
def readVertex : (K.V → Moves R) →ₗ[ℤ] Family.C0 P.visible Λ :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun n a x => (readout D R h (n x.val) a : Λ)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp }

/-- 構成16.12 の可視辺での読取射。入力は実際の係数群の値。 -/
def readEdge : (K.E → Moves R) →ₗ[ℤ] Family.C1 P.visible Λ :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun g a e => (readout D R h (g e.val) a : Λ)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp }

/-- 構成16.12 の頂点の座標式。 -/
theorem readVertex_apply (n : K.V → Moves R) (a) (x : (P.visible a).V) :
    readVertex P h Λ n a x = (readout D R h (n x.val) a : Λ) := rfl

/-- 構成16.12 の辺の座標式。 -/
theorem readEdge_apply (g : K.E → Moves R) (a) (e : (P.visible a).E) :
    readEdge P h Λ g a e = (readout D R h (g e.val) a : Λ) := rfl

/-- 構成16.12 の第一微分との可換性。可視端点は定義16.1 の支持の包含による。 -/
theorem read_diff (n : K.V → Moves R) :
    readEdge P h Λ (diff K R n) = (P.complex Λ).d 0 1 (readVertex P h Λ n) := by
  funext a e
  rw [P.d_zero, readVertex_apply, readVertex_apply, readEdge_apply, diff_apply,
    map_sub, Pi.sub_apply, Int.cast_sub]
  rfl

/-- 構成16.12 の単純グラフ上では、定義16.1 の診断の全ての辺値が閉じている。 -/
theorem diagnostic_closed (hk : Simple K) (y : Family.C1 P.visible Λ) :
    (P.complex Λ).d 1 2 y = 0 := by
  funext a f
  exact (hk.noFace.false f.val).elim

end SHIGURE.Diagnostic.Operation
