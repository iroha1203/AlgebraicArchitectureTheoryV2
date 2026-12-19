import Formal.SHIGURE.Part5.Diagnostics.ImageMiddle

/-!
# 構成16.5　成分への写像と元の対応の復元

## Implementation notes

持ち上げが退化するときだけ像を持たせず、それ以外は対応する成分または面自身を取る。射影との合成を出現ごとに確認する。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5 の細辺の像。 -/
def sendEdge (a : K.E) : Option (Links m hm) :=
  match h : m.e a with
  | none => none
  | some e => some (link m hm a e h)

/-- 構成16.5 の退化辺の像。 -/
theorem sendEdge_none (a : K.E) (h : m.e a = none) : sendEdge m hm a = none := by
  unfold sendEdge
  split <;> rename_i g
  · cases h.symm.trans g
    rfl
  · cases h.symm.trans g

/-- 構成16.5 の写る辺の像。 -/
theorem sendEdge_some (a : K.E) (e : M.E) (h : m.e a = some e) :
    sendEdge m hm a = some (link m hm a e h) := by
  unfold sendEdge
  split <;> rename_i g
  · cases h.symm.trans g
  · cases Option.some.inj (h.symm.trans g)
    rfl

/-- 構成16.5 の細面の像。 -/
def sendFace (f : K.F) : Option (Tiles m) :=
  match h : m.f f with
  | none => none
  | some b => some ⟨b,f,h⟩

/-- 構成16.5 の退化面の像。 -/
theorem sendFace_none (f : K.F) (h : m.f f = none) : sendFace m f = none := by
  unfold sendFace
  split <;> rename_i g
  · cases h.symm.trans g
    rfl
  · cases h.symm.trans g

/-- 構成16.5 の写る面の像。 -/
theorem sendFace_some (f : K.F) (b : M.F) (h : m.f f = some b) :
    sendFace m f = some ⟨b,f,h⟩ := by
  unfold sendFace
  split <;> rename_i g
  · cases h.symm.trans g
  · cases Option.some.inj (h.symm.trans g)
    rfl

/-- 構成16.5 の細セル系から持ち上げの成分への写像。 -/
def factor : CellMap K (middle m hm) := ⟨mark m hm,sendEdge m hm,sendFace m⟩

/-- 構成16.5 の原始セル対応の分解。 -/
theorem factor_project : (factor m hm).thenMap (project m hm) = m := by
  apply CellMap.ext
  · rfl
  · funext a
    change (sendEdge m hm a).bind _ = m.e a
    cases h : m.e a with
    | none => rw [sendEdge_none m hm a h]; rfl
    | some e => rw [sendEdge_some m hm a e h]; rfl
  · funext f
    change (sendFace m f).bind _ = m.f f
    cases h : m.f f with
    | none => rw [sendFace_none m f h]; rfl
    | some b => rw [sendFace_some m f b h]; rfl

end SHIGURE.Diagnostic.Image
