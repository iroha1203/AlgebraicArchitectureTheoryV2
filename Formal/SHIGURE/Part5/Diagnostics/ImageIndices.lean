import Formal.SHIGURE.Part5.Diagnostics.ImageCases

/-!
# 構成16.5　辺と面の出現の分類

## Implementation notes

負号をもつ辺の像で退化面を分ける。混在面ではこの像が粗辺を一意に定め、残る写る辺との組がグラフの辺を定める。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5 の退化辺。 -/
abbrev VerticalEdge := {a // m.e a = none}

/-- 構成16.5 の写る辺。 -/
abbrev HorizontalEdge := {a // (m.e a).isSome}

/-- 構成16.5 の三辺とも退化した面。三辺の判定は `vertical_iff` による。 -/
abbrev VerticalFace := {f // m.f f = none ∧ m.e (K.e02 f) = none}

/-- 構成16.5 の混在面。 -/
abbrev MixedFace := {f // m.f f = none ∧ (m.e (K.e02 f)).isSome}

/-- 構成16.5 の写る面。 -/
abbrev HorizontalFace := {f // (m.f f).isSome}

include hm in
/-- 構成16.5 の垂直な面の判定。命題16.2 の条件から面の退化も導く。 -/
theorem vertical_iff (f : K.F) :
    m.f f = none ∧ m.e (K.e02 f) = none ↔
    m.e (K.e01 f) = none ∧ m.e (K.e02 f) = none ∧ m.e (K.e12 f) = none := by
  constructor
  · rintro ⟨h,g⟩
    rcases face_cases m hm f h with p | ⟨_,_,h',_⟩ | ⟨_,_,h',_⟩
    · exact p
    · rw [g] at h'; contradiction
    · rw [g] at h'; contradiction
  · rintro ⟨_,g,_⟩
    refine ⟨?_,g⟩
    cases h : m.f f with
    | none => rfl
    | some b =>
      have p := (hm.face f b h).2.1
      rw [g] at p
      contradiction

/-- 構成16.5 の粗頂点上の頂点。 -/
abbrev OverVertex (c : M.V) := {v // m.v v = c}

/-- 構成16.5 の粗辺上の持ち上げ。 -/
abbrev OverEdge (e : M.E) := {a // m.e a = some e}

/-- 構成16.5 の粗面上の離散集合。 -/
abbrev Psi (b : M.F) := {f // m.f f = some b}

/-- 構成16.5 の粗辺上の持ち上げを結ぶ混在面。 -/
abbrev OverMixed (e : M.E) := {f // m.f f = none ∧ m.e (K.e02 f) = some e}

include hm in
/-- 構成16.5 の混在面では e02 以外の二辺のうち片方だけが同じ粗辺に写る。 -/
theorem mixed_cases {e : M.E} (f : OverMixed m e) :
    (m.e (K.e01 f.val) = none ∧ m.e (K.e12 f.val) = some e) ∨
    (m.e (K.e01 f.val) = some e ∧ m.e (K.e12 f.val) = none) := by
  obtain ⟨x,h,g⟩ := f
  rcases face_cases m hm x h with ⟨_,p,_⟩ | ⟨a,b,p,c⟩ | ⟨a,b,p,c⟩
  · rw [g] at p; contradiction
  · cases Option.some.inj (p.symm.trans g)
    exact Or.inl ⟨b,c⟩
  · cases Option.some.inj (p.symm.trans g)
    exact Or.inr ⟨b,c⟩

end SHIGURE.Diagnostic.Image
