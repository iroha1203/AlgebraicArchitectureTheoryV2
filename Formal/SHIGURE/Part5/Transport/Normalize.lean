import Mathlib.CategoryTheory.Idempotents.Karoubi

/-!
# 定義15.3・定理15.4　冪等射による正規化

## Implementation notes

Mathlib の Karoubi 圏を直接使う。冪等性は自己射の等式で、分裂は商と切断に対する二つの等式で与える。
-/

open CategoryTheory CategoryTheory.Idempotents

noncomputable section
namespace SHIGURE.Transport.Normalization
variable {C : Type*} [Category C] {X Y Q : C} (a : X ≅ Y) (d : Y ⟶ Y)

/-- 定理15.4 の β。同型 a の後に指定された自己射 d を施す。 -/
def beta := a.hom ≫ d

/-- 定理15.4 の e。指定された自己射を同型で定義域に移す。 -/
def induced := a.hom ≫ d ≫ a.inv

/-- 定理15.4 の γ。正規化に続けて比較同型の逆を施す。 -/
def gamma := d ≫ a.inv

/-- 定理15.4(1)。d の冪等性を共役で移す。 -/
theorem induced_idem (h : d ≫ d = d) : induced a d ≫ induced a d = induced a d := by
  simp only [induced, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc d d, h]

/-- 定理15.4(2)。比較が同型で d が冪等なら、元の圏での β の可逆性は d が恒等であることと同値。 -/
theorem beta_isIso_iff (h : d ≫ d = d) : IsIso (beta a d) ↔ d = 𝟙 Y := by
  constructor
  · intro H
    apply (cancel_epi (beta a d)).mp
    rw [Category.comp_id]
    change (a.hom ≫ d) ≫ d = _
    rw [Category.assoc, h]
    rfl
  · rintro rfl
    rw [beta, Category.comp_id]
    infer_instance

/-- 定義15.3 の分裂の切断条件から合成の冪等性を得る補題。 -/
theorem split_idem (q : Y ⟶ Q) (s : Q ⟶ Y) (r : s ≫ q = 𝟙 Q) :
    (q ≫ s) ≫ q ≫ s = q ≫ s := by
  rw [Category.assoc, ← Category.assoc s, r, Category.id_comp]

/-- 定理15.4(3)。元の圏に分裂を仮定せず、同型 a と冪等性 h から像の同型を作る。 -/
def imageIso (h : d ≫ d = d) :
    (⟨X, induced a d, induced_idem a d h⟩ : Karoubi C) ≅ ⟨Y, d, h⟩ where
  hom := ⟨beta a d, by
    change induced a d ≫ beta a d ≫ d = beta a d
    simp only [induced, beta, Category.assoc, Iso.inv_hom_id_assoc, h]⟩
  inv := ⟨gamma a d, by
    change d ≫ gamma a d ≫ induced a d = gamma a d
    simp only [induced, gamma, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc d d, h]⟩
  hom_inv_id := Karoubi.hom_ext _ _ (by
    change beta a d ≫ gamma a d = induced a d
    rw [beta, gamma, Category.assoc, ← Category.assoc d d, h]; rfl)
  inv_hom_id := Karoubi.hom_ext _ _ (by
    change gamma a d ≫ beta a d = d
    rw [gamma, beta, Category.assoc, Iso.inv_hom_id_assoc, h])

/-- 定義15.3。元の圏での分裂の二式 r,e を使い、冪等射の像と商を同定する。 -/
def splitIso (q : Y ⟶ Q) (s : Q ⟶ Y) (r : s ≫ q = 𝟙 Q) (e : q ≫ s = d)
    (h : d ≫ d = d) : (⟨Y, d, h⟩ : Karoubi C) ≅ (toKaroubi C).obj Q where
  hom := ⟨q, by change d ≫ q ≫ 𝟙 Q = q; rw [← e, Category.comp_id, Category.assoc, r, Category.comp_id]⟩
  inv := ⟨s, by change 𝟙 Q ≫ s ≫ d = s; rw [← e, Category.id_comp, ← Category.assoc, r, Category.id_comp]⟩
  hom_inv_id := Karoubi.hom_ext _ _ e
  inv_hom_id := Karoubi.hom_ext _ _ r

/-- 定理15.4(3) の同型の順射を元の圏で読む補題。 -/
theorem imageIso_hom_f (h : d ≫ d = d) : (imageIso a d h).hom.f = beta a d := rfl

/-- 定理15.4(3) の同型の逆射を元の圏で読む補題。 -/
theorem imageIso_inv_f (h : d ≫ d = d) : (imageIso a d h).inv.f = gamma a d := rfl

/-- 定義15.3 の分裂から作る同型の順射は商写像。 -/
theorem splitIso_hom_f (q : Y ⟶ Q) (s : Q ⟶ Y) (r : s ≫ q = 𝟙 Q) (e : q ≫ s = d)
    (h : d ≫ d = d) : (splitIso d q s r e h).hom.f = q := rfl

/-- 定義15.3 の分裂から作る同型の逆射は指定された切断。 -/
theorem splitIso_inv_f (q : Y ⟶ Q) (s : Q ⟶ Y) (r : s ≫ q = 𝟙 Q) (e : q ≫ s = d)
    (h : d ≫ d = d) : (splitIso d q s r e h).inv.f = s := rfl

end SHIGURE.Transport.Normalization
