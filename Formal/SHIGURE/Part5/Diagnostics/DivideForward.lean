import Formal.SHIGURE.Part5.Diagnostics.DividePattern

/-!
# 定理16.22　辺分割表の全接続条件

## Implementation notes

中心面で特定の追加辺を取る条件を位置の対の等式に戻す。これにより同一面内の複数回の使用があっても全出現条件の両向きを示せる。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Division
open scoped Classical
variable (e : K.E)

/-- 定理16.22 の出現辺は元の位置だけで選ばれる。 -/
theorem link_eq_inr (g : K.F) (i : Fin 3) (o : Occ (K := K) e) :
    link e g i = .inr o ↔ g = o.val.1 ∧ i = o.val.2 := by
  constructor
  · intro h
    by_cases he : side K g i = e
    · rw [link_of_eq _ _ _ he] at h
      cases Sum.inr.inj h
      exact ⟨rfl,rfl⟩
    · rw [link_of_ne _ _ _ he] at h
      cases h
  · rintro ⟨rfl,rfl⟩
    exact link_of_eq _ _ _ o.property

/-- 定理16.22 の辺分割は出現集合を添字として常に逆パターンを持つ。 -/
def pattern (U : Support K T) : Pattern (support e U) (Occ (K := K) e) where
  c := none
  b := some none
  d o := some (some (.inr o))
  t := Sum.inr
  center o := .inl o.val.1
  pos o := o.val.2
  join := rfl
  vs := by intro h; cases h
  vt := by intro h; cases h
  cb := by intro h; cases h
  dc _ := by intro h; cases h
  db _ := by intro h; cases h
  inj_d := fun _ _ h => Sum.inr.inj (Option.some.inj (Option.some.inj h))
  inj_t := Sum.inr_injective
  separate _ _ := by intro h; cases h
  first _ := rfl
  middle _ := rfl
  last _ := rfl
  sv := rfl
  sc := rfl
  sd _ := rfl
  st _ := rfl
  incident a := by
    change Option (Option (Link (K := K) e)) at a
    change _ ∨ _ ↔ a = none ∨ a = some none
    rcases a with _ | (_ | a) <;> simp [c_ends,b_ends,link_ends]
  at_c g i := by
    change K.F ⊕ Occ (K := K) e at g
    cases g <;> match i with
    | 0 | 1 | 2 => simp [center_side,extra_sides]
  at_b g i := by
    change K.F ⊕ Occ (K := K) e at g
    change @Eq (Option (Option (Link (K := K) e)))
      (side (cells (K := K) e) g i) (some none) ↔ _
    cases g <;> match i with
    | 0 | 1 | 2 => simp [center_side,extra_sides]
  at_d g i o := by
    change K.F ⊕ Occ (K := K) e at g
    change @Eq (Option (Option (Link (K := K) e)))
      (side (cells (K := K) e) g i) (some (some (.inr o))) ↔
        (g = Sum.inr o ∧ i = 1) ∨ (g = Sum.inl o.val.1 ∧ i = o.val.2)
    cases g <;> match i with
    | 0 | 1 | 2 => simp [center_side,extra_sides,link_eq_inr]

end Division

end SHIGURE.Diagnostic.Deformation
