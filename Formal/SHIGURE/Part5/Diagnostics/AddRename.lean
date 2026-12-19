import Formal.SHIGURE.Part5.Diagnostics.AddRecover
import Mathlib.Logic.Equiv.Option

/-!
# 定理16.22　復元した系への三角形再追加

## Implementation notes

削除した頂点と面に対して一点を戻す標準同型を使う。辺では c と b を異なる位置に戻すため同型を二度適用する。三つの全単射を明示し、元の入力への付け替えで全ての接続と支持を検査する。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Addition

namespace Pattern
open scoped Classical
variable (p : Pattern W)

/-- 定理16.22 の辺の二段階の削除。互いに異なる b と c を順に除く。 -/
private def rest : p.old.E ≃ {a : {x // x ≠ p.c} // a ≠ ⟨p.b,p.cb.symm⟩} where
  toFun a := ⟨⟨a.val,a.property.1⟩,fun h => a.property.2 (congrArg Subtype.val h)⟩
  invFun a := ⟨a.val.val,a.val.property,fun h => a.property (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- 定理16.22 の再追加で二つの辺の名前を戻す。 -/
private def edges : Option (Option p.old.E) ≃ L.E :=
  (Equiv.optionCongr ((Equiv.optionCongr p.rest).trans
    (Equiv.optionSubtypeNe (⟨p.b,p.cb.symm⟩ : {x // x ≠ p.c})))).trans (Equiv.optionSubtypeNe p.c)

/-- 定理16.22 の再追加から元の表全体への同型。新しい頂点、辺、面は削除した名前を取る。 -/
def rename : Rename (support p.retained p.oldSupport) W where
  v := Equiv.optionSubtypeNe (L.t p.c)
  e := p.edges
  f := Equiv.optionSubtypeNe p.f
  src
    | none => p.ends.1.symm
    | some none => p.ends.2.1
    | some (some _) => rfl
  tgt
    | none => rfl
    | some none => p.ends.2.2
    | some (some _) => rfl
  first
    | none => p.first.symm
    | some _ => rfl
  middle
    | none => p.middle.symm
    | some _ => rfl
  last
    | none => p.last.symm
    | some _ => rfl
  vertex
    | none => p.sv.symm
    | some _ => rfl
  edge
    | none => p.sc.symm
    | some none => p.sb.symm
    | some (some _) => rfl
  face
    | none => p.sf.symm
    | some _ => rfl

/-- 定理16.22 の再追加同型が削除した四つの名前を戻す公式。 -/
theorem rename_new :
    p.rename.v none = L.t p.c ∧ p.rename.e none = p.c ∧
    p.rename.e (some none) = p.b ∧ p.rename.f none = p.f :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- 定理16.22 の再追加同型は残した頂点・辺・面を元の名前に戻す。 -/
theorem rename_old :
    (∀ x : p.old.V, p.rename.v (some x) = x.val) ∧
    (∀ a : p.old.E, p.rename.e (some (some a)) = a.val) ∧
    (∀ g : p.old.F, p.rename.f (some g) = g.val) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end Pattern
end Addition

end SHIGURE.Diagnostic.Deformation
