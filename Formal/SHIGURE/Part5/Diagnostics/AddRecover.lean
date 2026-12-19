import Formal.SHIGURE.Part5.Diagnostics.AddPattern

/-!
# 定理16.22　三角形追加の逆パターンからの削除

## Implementation notes

指定された新セルを除いた部分型で各次数を作る。全接続条件を直接適用して、残る辺・面の incidence が削除したセルを参照しないことを確認する。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Addition

namespace Pattern
variable (p : Pattern W)

/-- 定理16.22 で保持する辺の条件。 -/
abbrev Stays (a : L.E) : Prop := a ≠ p.c ∧ a ≠ p.b

/-- 定理16.22 で保持する辺の両端は削除されない。 -/
theorem ends_stay {a : L.E} (h : p.Stays a) :
    L.s a ≠ L.t p.c ∧ L.t a ≠ L.t p.c :=
  not_or.mp ((p.incident a).not.mpr (not_or.mpr h))

/-- 定理16.22 で保持する面のどの出現も削除対象の辺を参照しない。 -/
theorem side_stays {g : L.F} (h : g ≠ p.f) (i : Fin 3) : p.Stays (side L g i) :=
  ⟨fun e => h ((p.at_c g i).mp e).1,fun e => h ((p.at_b g i).mp e).1⟩

/-- 定理16.22 の三角形追加の逆パターンから復元した元の系。 -/
def old : Cells.{u} where
  V := {x // x ≠ L.t p.c}
  E := {a // p.Stays a}
  F := {g // g ≠ p.f}
  s a := ⟨L.s a.val,(p.ends_stay a.property).1⟩
  t a := ⟨L.t a.val,(p.ends_stay a.property).2⟩
  e01 g := ⟨L.e01 g.val,p.side_stays g.property 0⟩
  e02 g := ⟨L.e02 g.val,p.side_stays g.property 1⟩
  e12 g := ⟨L.e12 g.val,p.side_stays g.property 2⟩
  v0 g := Subtype.ext (L.v0 g.val)
  v1 g := Subtype.ext (L.v1 g.val)
  v2 g := Subtype.ext (L.v2 g.val)

/-- 定理16.22 の復元された系の保持辺。 -/
def retained : p.old.E := ⟨p.e,p.ec,p.eb⟩

/-- 定理16.22 の復元において保持辺の名は元の e。 -/
theorem retained_val : (p.retained : p.old.E).val = p.e := rfl

/-- 定理16.22 の三角形削除後の支持。 -/
def oldSupport : Support p.old T where
  v x := W.v x.val
  e x := W.e x.val
  f x := W.f x.val

/-- 定理16.22 の三角形削除では全ての支持包含が元の表から従う。 -/
theorem old_mono (hw : W.FaceMono) : p.oldSupport.FaceMono where
  src x := hw.src x.val
  tgt x := hw.tgt x.val
  first x := hw.first x.val
  middle x := hw.middle x.val
  last x := hw.last x.val

end Pattern
end Addition

end SHIGURE.Diagnostic.Deformation
