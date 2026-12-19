import Formal.SHIGURE.Part5.Diagnostics.DividePattern

/-!
# 定理16.22　分割点の削除と元の辺の復元

## Implementation notes

残る面の各辺は c,b と異なる。追加辺なら共通の新しい名 none に置き換え、そうでなければ削除対象外である証明を付けて保持する。名前が変わっても始終点が変わらないことを先に示し、面の接続式を元の表から移す。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Division
open scoped Classical
variable {O : Type w}

namespace Pattern
variable (p : Pattern W O)

/-- 定理16.22 の分割点以外の頂点。 -/
abbrev Vertex := {x : L.V // x ≠ L.t p.c}

/-- 定理16.22 の保持する辺。分割辺と出現辺の全てを取り除く。 -/
abbrev Kept := {a : L.E // a ≠ p.c ∧ a ≠ p.b ∧ a ∉ Set.range p.d}

/-- 定理16.22 の中心面の型。追加面だけを取り除く。 -/
abbrev Central := {g : L.F // g ∉ Set.range p.t}

/-- 定理16.22 の残る各位置の辺は分割点に接する二辺と異なる。 -/
theorem other (g : p.Central) (i : Fin 3) :
    side L g.val i ≠ p.c ∧ side L g.val i ≠ p.b := by
  constructor
  · intro h
    obtain ⟨o,ho,_⟩ := (p.at_c _ _).mp h
    exact g.property ⟨o,ho.symm⟩
  · intro h
    obtain ⟨o,ho,_⟩ := (p.at_b _ _).mp h
    exact g.property ⟨o,ho.symm⟩

/-- 定理16.22 の復元で各位置に割り当てる辺。none が元の e。 -/
def replace (g : p.Central) (i : Fin 3) : Option p.Kept :=
  if h : side L g.val i ∈ Set.range p.d then none
  else some ⟨side L g.val i,(p.other g i).1,(p.other g i).2,h⟩

/-- 定理16.22 の出現辺は共通の復元辺になる。 -/
theorem replace_of_mem (g : p.Central) (i : Fin 3) (h : side L g.val i ∈ Set.range p.d) :
    p.replace g i = none := dif_pos h

/-- 定理16.22 の他の辺の名前は保たれる。 -/
theorem replace_of_notMem (g : p.Central) (i : Fin 3) (h : side L g.val i ∉ Set.range p.d) :
    p.replace g i = some ⟨side L g.val i,(p.other g i).1,(p.other g i).2,h⟩ := dif_neg h

/-- 定理16.22 の復元した辺の始点。 -/
def src : Option p.Kept → p.Vertex
  | none => ⟨L.s p.c,p.vs.symm⟩
  | some a => ⟨L.s a.val,fun h => (not_or.mpr ⟨a.property.1,a.property.2.1⟩)
      ((p.incident a.val).mp (.inl h))⟩

/-- 定理16.22 の復元した辺の終点。 -/
def tgt : Option p.Kept → p.Vertex
  | none => ⟨L.t p.b,p.vt.symm⟩
  | some a => ⟨L.t a.val,fun h => (not_or.mpr ⟨a.property.1,a.property.2.1⟩)
      ((p.incident a.val).mp (.inr h))⟩

/-- 定理16.22 の復元辺は c の始点から b の終点に向かう。 -/
theorem restored_ends :
    (p.src none).val = L.s p.c ∧ (p.tgt none).val = L.t p.b := ⟨rfl,rfl⟩

/-- 定理16.22 の保持した辺では両端を変えない。 -/
theorem kept_ends (a : p.Kept) :
    (p.src (some a)).val = L.s a.val ∧ (p.tgt (some a)).val = L.t a.val := ⟨rfl,rfl⟩

/-- 定理16.22 の復元では残る面の各辺の始終点が変わらない。 -/
theorem replace_ends (g : p.Central) (i : Fin 3) :
    (p.src (p.replace g i)).val = L.s (side L g.val i) ∧
    (p.tgt (p.replace g i)).val = L.t (side L g.val i) := by
  by_cases h : side L g.val i ∈ Set.range p.d
  · rw [p.replace_of_mem g i h]
    obtain ⟨o,ho⟩ := h
    rw [← ho]
    exact ⟨(p.ends o).1.symm,(p.ends o).2.symm⟩
  · rw [p.replace_of_notMem g i h]
    exact ⟨rfl,rfl⟩

/-- 定理16.22 の辺分割の逆パターンから得たセル系。 -/
def old : Cells.{u} where
  V := p.Vertex
  E := Option p.Kept
  F := p.Central
  s := p.src
  t := p.tgt
  e01 g := p.replace g 0
  e02 g := p.replace g 1
  e12 g := p.replace g 2
  v0 g := Subtype.ext (((p.replace_ends g 0).1.trans (L.v0 g.val)).trans
    (p.replace_ends g 1).1.symm)
  v1 g := Subtype.ext (((p.replace_ends g 0).2.trans (L.v1 g.val)).trans
    (p.replace_ends g 2).1.symm)
  v2 g := Subtype.ext (((p.replace_ends g 1).2.trans (L.v2 g.val)).trans
    (p.replace_ends g 2).2.symm)

/-- 定理16.22 の復元した各位置は置き換えた辺を取る。 -/
theorem old_side (g : p.Central) (i : Fin 3) :
    side p.old g i = p.replace g i := by
  match i with | 0 | 1 | 2 => rfl

end Pattern
end Division

end SHIGURE.Diagnostic.Deformation
