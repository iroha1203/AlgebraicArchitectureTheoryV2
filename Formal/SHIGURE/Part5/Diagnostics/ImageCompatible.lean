import Formal.SHIGURE.Part5.Diagnostics.ImageFactor

/-!
# 構成16.5　持ち上げ成分へのセル対応の整合性

## Implementation notes

粗セルへの射影だけでは、同じ粗辺上の異なる成分を区別できない。
退化辺は Φ の辺、混在面は Γ の辺とみて、それぞれの両端が同じ成分に属することを使う。
これにより命題16.2 の整数係数の条件を満たし、その双対化を ε の構成に使える。
-/

universe u
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5(3) の `mark` の補題。命題16.2 の退化辺は始点の像の上の Φ に属する。 -/
theorem mark_collapse (a : K.E) (h : m.e a = none) :
    mark m hm (K.s a) = mark m hm (K.t a) := by
  rw [mark_eq m hm (K.t a) (hm.collapse a h).symm]
  exact congrArg (Sigma.mk (m.v (K.s a)))
    (part_edge (phi m hm (m.v (K.s a))) ⟨a, h, rfl⟩)

/-- 構成16.5(3) の `sendEdge` の補題。命題16.2 の整合性の下で、混在面の
二つの非退化辺は Γ の同じ成分に写る。 -/
theorem sendEdge_mixed {e : M.E} (f : OverMixed m e) :
    sendEdge m hm (K.e02 f.val) = sendEdge m hm (other m hm f).val := by
  rw [sendEdge_some m hm _ e f.property.2, sendEdge_some m hm _ e (other m hm f).property]
  exact congrArg some (congrArg (Sigma.mk e) (part_edge (gamma m hm e) f))

/-- 構成16.5(3) の退化面での相殺。命題16.2 の零和から得た三つの型に対し、
垂直面では全項が零になり、混在面では `sendEdge_mixed` が二項を同一視する。 -/
theorem sendEdge_cancel (f : K.F) (h : m.f f = none) :
    CellMap.atom ℤ (sendEdge m hm (K.e01 f)) - CellMap.atom ℤ (sendEdge m hm (K.e02 f)) +
      CellMap.atom ℤ (sendEdge m hm (K.e12 f)) = 0 := by
  cases h02 : m.e (K.e02 f) with
  | none =>
    obtain ⟨h01, _, h12⟩ := (vertical_iff m hm f).mp ⟨h, h02⟩
    rw [sendEdge_none m hm _ h01, sendEdge_none m hm _ h02, sendEdge_none m hm _ h12,
      CellMap.atom_none, sub_self, add_zero]
  | some e =>
    let x : OverMixed m e := ⟨f, h, h02⟩
    have eq := sendEdge_mixed m hm x
    rcases mixed_cases m hm x with ⟨h01, _⟩ | ⟨h01, h12⟩
    · rw [other_left m hm x h01] at eq
      rw [sendEdge_none m hm _ h01, eq, CellMap.atom_none, zero_sub, neg_add_cancel]
    · rw [other_right m hm x h01] at eq
      rw [sendEdge_none m hm _ h12, eq, CellMap.atom_none, sub_self, add_zero]

/-- 構成16.5(3) の ε を命題16.2 のコチェイン写像として得るための整合性。
入力は同命題の原始セル対応 `m` とその辺・面の条件 `hm`。 -/
theorem factor_compatible : (factor m hm).Compatible where
  edge a b h := by
    change sendEdge m hm a = some b at h
    cases g : m.e a with
    | none => rw [sendEdge_none m hm a g] at h; contradiction
    | some e =>
      rw [sendEdge_some m hm a e g] at h
      cases h
      exact ⟨(start_link m hm a e g).symm, (finish_link m hm a e g).symm⟩
  collapse a h := by
    apply mark_collapse m hm a
    rw [← factor_project m hm, CellMap.thenMap_e, h]
    rfl
  face f t h := by
    change sendFace m f = some t at h
    cases g : m.f f with
    | none => rw [sendFace_none m f g] at h; contradiction
    | some b =>
      rw [sendFace_some m f b g] at h
      cases h
      obtain ⟨h01, h02, h12⟩ := hm.face f b g
      exact ⟨sendEdge_some m hm _ _ h01, sendEdge_some m hm _ _ h02, sendEdge_some m hm _ _ h12⟩
  cancel f h := by
    apply sendEdge_cancel m hm f
    rw [← factor_project m hm, CellMap.thenMap_f, h]
    rfl

end SHIGURE.Diagnostic.Image
