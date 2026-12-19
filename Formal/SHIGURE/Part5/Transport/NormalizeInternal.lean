import Formal.SHIGURE.Part5.Transport.Normalize

/-!
# 定義15.3　Karoubi 圏での分裂

## Implementation notes

Mathlib の Karoubi.Hom とその合成に対し、左右の等式による特徴づけと、分裂の両射が元の射そのものであることを示す。
-/

open CategoryTheory CategoryTheory.Idempotents

noncomputable section
namespace SHIGURE.Transport.Normalization
variable {C : Type*} [Category C] {P Q : Karoubi C}

/-- 定義15.3 の射の特徴づけ。対象の冪等性のもとで両側条件は二つの片側条件と同値。 -/
theorem absorbs_iff (f : P.X ⟶ Q.X) :
    P.p ≫ f ≫ Q.p = f ↔ P.p ≫ f = f ∧ f ≫ Q.p = f := by
  constructor
  · intro h
    let g : P ⟶ Q := ⟨f, h⟩
    exact ⟨Karoubi.p_comp g, Karoubi.comp_p g⟩
  · rintro ⟨l,r⟩
    rw [r, l]

/-- 定義15.3。元の圏の分裂を使わず、完備化内部の任意の冪等射をその下の自己射を持つ対象で分裂する。 -/
theorem internal_split (a : P ⟶ P) (h : a ≫ a = a) :
    ∃ (T : Karoubi C) (q : P ⟶ T) (s : T ⟶ P),
      s ≫ q = 𝟙 T ∧ q ≫ s = a ∧ T.X = P.X ∧ HEq T.p a.f ∧ HEq q.f a.f ∧ HEq s.f a.f := by
  have e : a.f ≫ a.f = a.f := congrArg Karoubi.Hom.f h
  let T : Karoubi C := ⟨P.X, a.f, e⟩
  let q : P ⟶ T := ⟨a.f, by change P.p ≫ a.f ≫ a.f = a.f; rw [e, Karoubi.p_comp]⟩
  let s : T ⟶ P := ⟨a.f, by change a.f ≫ a.f ≫ P.p = a.f; rw [Karoubi.comp_p, e]⟩
  exact ⟨T, q, s, Karoubi.hom_ext _ _ e, Karoubi.hom_ext _ _ e, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end SHIGURE.Transport.Normalization
