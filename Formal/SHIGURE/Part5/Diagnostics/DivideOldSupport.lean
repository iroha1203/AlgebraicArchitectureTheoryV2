import Formal.SHIGURE.Part5.Diagnostics.DivideRecover

/-!
# 定理16.22　辺分割の逆パターンから復元した系の支持

## Implementation notes

§16.8 の指定に従い、復元辺 `none` の支持を終点側の辺 `b` から読む。
出現辺を一つ選んで支持を定める方法では、出現集合が空のときに復元できない。
各位置で辺の置換が支持を保つことを示し、中心面から三辺への包含を入力から移す。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation.Division.Pattern

variable {L : Cells.{u}} {T : Type v} {W : Support L T} {O : Type w} (p : Pattern W O)

/-- 定理16.22 の逆パターンの入力表から、残るセルと復元辺に支持を割り当てる。 -/
def oldSupport : Support p.old T where
  v x := W.v x.val
  e
    | none => W.e p.b
    | some a => W.e a.val
  f g := W.f g.val

/-- 定理16.22 の `oldSupport` の計算式。保持した頂点では入力の支持を使う。 -/
theorem oldSupport_vertex (x : p.Vertex) : p.oldSupport.v x = W.v x.val := rfl

/-- 定理16.22 の `oldSupport` の計算式。保持した辺では入力の支持を使う。 -/
theorem oldSupport_some (a : p.Kept) : p.oldSupport.e (some a) = W.e a.val := rfl

/-- 定理16.22 の `oldSupport` の計算式。逆パターンの指定通り復元辺は b の支持を持つ。 -/
theorem oldSupport_none : p.oldSupport.e none = W.e p.b := rfl

/-- 定理16.22 の `oldSupport` の計算式。中心面では入力の支持を使う。 -/
theorem oldSupport_face (g : p.Central) : p.oldSupport.f g = W.f g.val := rfl

/-- 定理16.22 の `replace` の支持公式。逆パターンで各出現辺と b の支持が等しいことを使う。 -/
theorem replace_support (g : p.Central) (i : Fin 3) :
    p.oldSupport.e (p.replace g i) = W.e (side L g.val i) := by
  by_cases h : side L g.val i ∈ Set.range p.d
  · rw [p.replace_of_mem g i h, p.oldSupport_none]
    obtain ⟨o, ho⟩ := h
    rw [← ho, p.sd o]
  · rw [p.replace_of_notMem g i h]
    exact p.oldSupport_some _

/-- 定理16.22 の復元に必要な face 単調性。定義16.1 の入力の単調性と
逆パターンの接続式・支持等式から、復元辺の両端と全ての中心面で包含が従う。 -/
theorem old_mono (hw : W.FaceMono) : p.oldSupport.FaceMono where
  src
    | none => (hw.src p.b).trans (le_of_eq ((congrArg W.v p.join.symm).trans p.sv))
    | some a => hw.src a.val
  tgt
    | none => hw.tgt p.b
    | some a => hw.tgt a.val
  first g := (hw.first g.val).trans (le_of_eq (p.replace_support g 0).symm)
  middle g := (hw.middle g.val).trans (le_of_eq (p.replace_support g 1).symm)
  last g := (hw.last g.val).trans (le_of_eq (p.replace_support g 2).symm)

end SHIGURE.Diagnostic.Deformation.Division.Pattern
