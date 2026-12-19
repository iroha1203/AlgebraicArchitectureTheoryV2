import Formal.SHIGURE.Part5.Transport.SectionCriterion
import Formal.SHIGURE.Part5.Transport.LiftReflection

/-!
# 第15章 §15.5　適合持ち上げの短完全列

## Implementation notes

核として定理15.8 の L をそのまま使う。制限準同型の核との等号で短完全性を示し、ずれの計算には選択した元を変えずに核の型だけを移す。
-/

namespace SHIGURE.Transport.Lifting

variable {G Q : Type*} [Group G] [Group Q] (r : G →* Q)
  (Γ : Subgroup G) (Δ : Subgroup Q) (h : Γ.map r ≤ Δ)
  (hs : Function.Surjective (restricted r Γ Δ h))

/-- 第15章 §15.5 の短完全列。定理15.8 の右作用に使った群 L が左端となる。 -/
def liftExtension : GroupExtension (kernel r Γ) Γ Δ where
  inl := (kernel r Γ).subtype
  rightHom := restricted r Γ Δ h
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := (Subgroup.range_subtype _).trans (restricted_ker r Γ Δ h).symm
  rightHom_surjective := hs

/-- 第15章 §15.5 の群拡大の包含は定理15.8 の核からの包含である。 -/
theorem liftExtension_inl : (liftExtension r Γ Δ h hs).inl = (kernel r Γ).subtype := rfl

/-- 第15章 §15.5 の群拡大の射影は制限準同型である。 -/
theorem liftExtension_rightHom :
    (liftExtension r Γ Δ h hs).rightHom = restricted r Γ Δ h := rfl

variable {r Γ Δ h hs} (s : (extension (restricted r Γ Δ h) hs).Section)

/-- 第15章 §15.5 の適合持ち上げのずれ。定理15.8 の L の元として表す。 -/
def liftDefect (x y : Δ) : kernel r Γ :=
  ⟨(defect s x y).val, by rw [← restricted_ker r Γ Δ h]; exact (defect s x y).property⟩

/-- 第15章 §15.5 のずれの式。 -/
theorem liftDefect_val (x y : Δ) :
    (liftDefect s x y).val = s x * s y * (s (x*y))⁻¹ := defect_val s x y

/-- 第15章 §15.5 の適合持ち上げの判定。全ての対のずれが単位なら同じ写像が群切断になる。 -/
theorem liftDefect_iff (h1 : s 1 = 1) :
    (∀ x y, liftDefect s x y = 1) ↔
      ∃ t : (liftExtension r Γ Δ h hs).Splitting, ∀ x, t x = s x := by
  constructor
  · intro hd
    have H : ∀ x y, defect s x y = 1 := fun x y => Subtype.ext (congrArg (fun k : kernel r Γ => k.val) (hd x y))
    obtain ⟨t, ht⟩ := (defect_eq_one_iff_exists_splitting s h1).mp H
    exact ⟨{ toMonoidHom := t.toMonoidHom
             rightInverse_rightHom := t.rightInverse_rightHom },
      fun x => congrArg (fun u => u.toFun x) ht⟩
  · rintro ⟨t,ht⟩ x y
    apply Subtype.ext
    rw [liftDefect_val, ← ht, ← ht, ← ht, map_mul, mul_inv_cancel]
    rfl

end SHIGURE.Transport.Lifting
