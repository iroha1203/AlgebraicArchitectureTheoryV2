import Formal.SHIGURE.Part5.Arithmetic.IntegerAffineKernel

/-!
# 例16.30　一頂点の整数アフィン操作

## Implementation notes

固定する r の平行移動量を t とし、元の塔と二倍比較の目標を同じセル表示上で扱う。左路 a,e,a と右路 e,r は第11章の経路の順に列挙する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine

/-- 例16.30 の三つのループ名。 -/
inductive Name
  /-- 固定された反転。 -/
  | a
  /-- 固定された平行移動。 -/
  | r
  /-- 変更を許す唯一の操作。 -/
  | e

/-- 例16.30 のセル表示の唯一の頂点。 -/
abbrev vertex := Quiver.SingleObj.star Name

/-- 例16.30 の各名前に対応するループ。 -/
def loop (n : Name) : Edge (Quiver.SingleObj Name) := ⟨vertex, vertex, n⟩

/-- 例16.30 の三つのループが全ての辺を尽くす。 -/
theorem edges (d : Edge (Quiver.SingleObj Name)) :
    d = loop .a ∨ d = loop .r ∨ d = loop .e := by
  rcases d with ⟨⟨⟩,⟨⟩,_|_|_⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- 例16.30 の面の Law と空の 3 セル系。 -/
def cells : Cells.{0,0,0,0} (Quiver.SingleObj Name) where
  F := Unit
  src _ := vertex
  tgt _ := vertex
  left _ := ((loop .a).2.2.toPath.cons (loop .e).2.2).cons (loop .a).2.2
  right _ := (loop .e).2.2.toPath.cons (loop .r).2.2
  G := Empty
  start g := g.elim
  finish g := g.elim
  initial g := g.elim
  final g := g.elim
  upper g := g.elim
  lower g := g.elim

/-- 例16.30 の有限性。 -/
theorem finite_cells : cells.IsFinite where
  vertices := by change Finite Unit; infer_instance
  edges := by
    let f : Fin 3 → Edge (Quiver.SingleObj Name) := fun i =>
      if i = 0 then loop .a else if i = 1 then loop .r else loop .e
    apply Finite.of_surjective f
    intro d
    rcases edges d with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  faces := by change Finite Unit; infer_instance
  triples := by change Finite Empty; infer_instance

/-- 例16.30 の元の操作。t = 1 と 2 で比較の始域と終域を取る。 -/
def ops (t : ℤ) (d : Edge (Quiver.SingleObj Name)) : Aff :=
  match d.2.2 with
  | .a => affine 0 (-1)
  | .r => affine t 1
  | .e => affine 0 1

/-- 例16.30 の基準は各操作それ自身。再選択と持ち上げを恒等とする。 -/
def choice (t : ℤ) : Selection linear terminal (fun _ : Quiver.SingleObj Name => point) where
  original := ops t
  strong _ := strong_total _
  projected _ := Strong.iso terminal (asIso _)
  core _ := 1
  lift _ := 1
  over _ := map_one _
  comm _ := comm

/-- 例16.30 の基準操作は元の操作に一致する。 -/
theorem choice_base (t : ℤ) (d : Edge (Quiver.SingleObj Name)) :
    (choice t).base d = ops t d := by
  change (show point ⟶ point from ops t d) ≫ 𝟙 _ = _
  rw [Category.comp_id]

end SHIGURE.Ariadne.IntegerAffine
