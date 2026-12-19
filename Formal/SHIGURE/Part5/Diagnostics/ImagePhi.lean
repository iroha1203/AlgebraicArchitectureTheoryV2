import Formal.SHIGURE.Part5.Diagnostics.ImageIndices

/-!
# 構成16.5　粗頂点上のセル系

## Implementation notes

退化辺の始点の像だけを指定し、終点は命題16.2 の整合性から得る。退化面の三辺は整数の退化条件から得る。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5 の粗頂点上の辺。 -/
abbrev OverVertical (c : M.V) := {a // m.e a = none ∧ m.v (K.s a) = c}

/-- 構成16.5 の粗頂点上の面。 -/
abbrev OverFace (c : M.V) :=
  {f // (m.f f = none ∧ m.e (K.e02 f) = none) ∧ m.v (K.s (K.e01 f)) = c}

variable (c : M.V)

/-- 構成16.5 の粗頂点上のセル系。命題16.2 の退化辺と退化面の条件を使う。 -/
def phi : Cells.{u} where
  V := OverVertex m c
  E := OverVertical m c
  F := OverFace m c
  s a := ⟨K.s a.val,a.property.2⟩
  t a := ⟨K.t a.val,(hm.collapse _ a.property.1).symm.trans a.property.2⟩
  e01 f := ⟨K.e01 f.val, ((vertical_iff m hm _).mp f.property.1).1, f.property.2⟩
  e02 f := ⟨K.e02 f.val, f.property.1.2, (congrArg m.v (K.v0 f.val).symm).trans f.property.2⟩
  e12 f :=
    let h := (vertical_iff m hm _).mp f.property.1
    ⟨K.e12 f.val, h.2.2, (congrArg m.v (K.v1 f.val).symm).trans
      ((hm.collapse _ h.1).symm.trans f.property.2)⟩
  v0 f := Subtype.ext (K.v0 f.val)
  v1 f := Subtype.ext (K.v1 f.val)
  v2 f := Subtype.ext (K.v2 f.val)

end SHIGURE.Diagnostic.Image
