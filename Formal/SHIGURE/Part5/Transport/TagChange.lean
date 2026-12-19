import Formal.SHIGURE.Part5.Transport.TagModel

/-!
# 例15.13　冪等射と可逆なタグ交換

## Implementation notes

定数化とタグ交換は共に意味射だが、二つの合成は同じ矢を異なる矢へ送る。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Tag

/-- 例15.13 の意味射を頂点に適用する式。 -/
theorem act_vertex (v : ZMod 2 → ZMod 2) (t : Edge → ZMod 2) (x : ZMod 2) :
    (act v t).hom.onSort false x = v x := rfl

/-- 例15.13 の意味射を矢に適用する式。 -/
theorem act_edge (v : ZMod 2 → ZMod 2) (t : Edge → ZMod 2) (x : Edge) :
    (act v t).hom.onSort true x = (v x.1, v x.2.1, t x) := rfl

/-- 例15.13 の端点だけを潰す正規化。 -/
def d := act (fun _ => 0) (fun x => x.2.2)

/-- 例15.13 の始点に依存するタグ交換。 -/
def h := act id (fun x => x.2.2 + x.1)

/-- 例15.13 の正規化の冪等性。 -/
theorem d_idem : d ≫ d = d := by
  apply Model.hom_ext
  intro s
  change Bool at s
  cases s <;> intro x <;> rfl

/-- 例15.13 の変更は自身の逆射。 -/
theorem h_twice : h ≫ h = 𝟙 model := by
  apply Model.hom_ext
  intro s
  change Bool at s
  cases s <;> intro x
  · rfl
  · change Edge at x
    change (x.1, x.2.1, x.2.2 + x.1 + x.1) = x
    rw [add_assoc, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]

/-- 例15.13 の可逆な変更を意味圏の自己同型にする。 -/
def swap : model ≅ model := ⟨h, h, h_twice, h_twice⟩

/-- 例15.13 の二つの合成を検査する矢。 -/
def sample : Edge := (1,1,0)

/-- 例15.13 で正規化してから交換した結果。 -/
theorem normalize_first :
    (d ≫ h).hom.onSort true sample = ((0,0,0) : Edge) := rfl

/-- 例15.13 で交換してから正規化した結果。 -/
theorem swap_first :
    (h ≫ d).hom.onSort true sample = ((0,0,1) : Edge) := rfl

/-- 例15.13 の意味圏で可換性が破れる。 -/
theorem not_commute : d ≫ h ≠ h ≫ d := by
  intro e
  have a := congrArg (fun f : model ⟶ model => (show Edge from f.hom.onSort true sample)) e
  change (d ≫ h).hom.onSort true sample = (h ≫ d).hom.onSort true sample at a
  rw [normalize_first, swap_first] at a
  exact (zero_ne_one : (0 : ZMod 2) ≠ 1) (congrArg (fun y : Edge => y.2.2) a)

end SHIGURE.Transport.Tag
