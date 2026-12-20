import Formal.SHIGURE.Part5.Numbering.NumberComponent
import Formal.SHIGURE.Part5.Numbering.NumberStabilizer
import Formal.SHIGURE.Part5.Numbering.NumberSection

/-!
# 命題D.9・定理16.32　成分上での根の選択と不動な番号

## Implementation notes

成分上の一つの根と基底から来る切断を基点で比較し、一致集合の開閉性で成分全体へ延ばす。
逆向きは番号を変えても基点上の値が同じことを像の補題に渡す。被覆の切断の存在を仮定しない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)
  (w : Fiber x (forget q n)) [ConnectedSpace U]

/-- 命題D.9 の指定成分上の i 番目の根。 -/
def branch (i : Fin n) : (component x (forget q n) w).toScheme ⟶ R :=
  (component x (forget q n) w).ι ≫ entry q n i

/-- 命題D.9 の番号に対応する根は基底上の射。 -/
theorem branch_comp (i : Fin n) : branch q n x w i ≫ q = componentMap x (forget q n) w := by
  rw [branch, Category.assoc, entry_comp]

/-- 命題D.9 の成分上の幾何点での値は番号付けから直接読める。 -/
theorem branch_value (i : Fin n) (v : Fiber x (componentMap x (forget q n) w)) :
    push x _ _ (branch_comp q n x w i) v =
      entries q n x (includePoint x (forget q n) w v) i := by
  apply Subtype.ext
  exact (Category.assoc _ _ _).symm

/-- 命題D.9 の連結成分上で選んだ根の番号は、基点での値により一意に決まる。 -/
theorem branch_eq (i : Fin n) (a : (component x (forget q n) w).toScheme ⟶ R)
    (ha : a ≫ q = componentMap x (forget q n) w)
    (hv : push x _ a ha (start x (forget q n) w) = entries q n x w i) :
    branch q n x w i = a := by
  apply eq_of_point_eq q _ _ ((branch_comp q n x w i).trans ha.symm)
    (start x (forget q n) w).val
  have h := branch_value q n x w i (start x (forget q n) w)
  rw [includePoint_start] at h
  exact congrArg Subtype.val (h.trans hv.symm)

/-- 命題D.9 の大域切断が存在すると、その番号は成分を保つ全置換で不動。 -/
theorem fixed_of_section (i : Fin n) (s : Section q)
    (hs : evaluate x q s = entries q n x w i) :
    ∀ γ : stabilizer q n x w, γ.val i = i := by
  let p := componentMap x (forget q n) w
  have ha : (p ≫ s.val) ≫ q = p := by rw [Category.assoc, s.property, Category.comp_id]
  have hv (v : Fiber x p) : push x p _ ha v = entries q n x w i := by
    refine Eq.trans ?_ hs
    apply Subtype.ext
    change v.val ≫ p ≫ s.val = x ≫ s.val
    rw [← Category.assoc, v.property]
  have eq := branch_eq q n x w i _ ha (hv (start x (forget q n) w))
  intro γ
  obtain ⟨v, e⟩ := (mem_range_includePoint x (forget q n) w _).mpr
    ((mem_stabilizer_iff q n x w γ.val).mp γ.property)
  apply entries_injective q n x w
  rw [← entries_act, ← e, ← branch_value, ← hv v]
  exact Subtype.ext (congrArg (v.val ≫ ·) eq)

/-- 命題D.9 の固定点判定。全根の列挙 e は幾何ファイバーの濃度を表す。
代数閉性は開閉な像から切断を取り出すために用いる。 -/
theorem section_iff_fixed [IsAlgClosed Ω] (e : Fin n ≃ Fiber x q) (i : Fin n) :
    (∃ s : Section q, evaluate x q s = entries q n x w i) ↔
      ∀ γ : stabilizer q n x w, γ.val i = i := by
  constructor
  · rintro ⟨s, hs⟩
    exact fixed_of_section q n x w i s hs
  intro h
  have hw := branch_value q n x w i (start x (forget q n) w)
  rw [includePoint_start] at hw
  rw [← hw]
  apply exists_section
  intro v
  rw [hw, branch_value]
  obtain ⟨σ, hσ⟩ := (shifts q n x e w).surjective (includePoint x (forget q n) w v)
  rw [shifts_apply] at hσ
  have hm : σ ∈ stabilizer q n x w :=
    (mem_stabilizer_iff q n x w σ).mpr
      ((mem_range_includePoint x (forget q n) w _).mp ⟨v, hσ.symm⟩)
  have hi : σ i = i := h ⟨σ, hm⟩
  rw [← hσ, entries_act, hi]

end SHIGURE.Diagnostic.Numbering
