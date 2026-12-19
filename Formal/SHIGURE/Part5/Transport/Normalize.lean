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

/-- 同型の後に冪等射を施す。 -/
def beta := a.hom ≫ d

/-- 定義域に移した冪等射。 -/
def induced := a.hom ≫ d ≫ a.inv

/-- 正規化された像からの逆向きの射。 -/
def gamma := d ≫ a.inv

/-- 冪等射の共役も冪等射である。 -/
theorem induced_idem (h : d ≫ d = d) : induced a d ≫ induced a d = induced a d := by
  simp only [induced, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc d d, h]

/-- 元の圏での可逆性の完全な判定。 -/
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

/-- 分裂から冪等性が従う。 -/
theorem split_idem (q : Y ⟶ Q) (s : Q ⟶ Y) (r : s ≫ q = 𝟙 Q) :
    (q ≫ s) ≫ q ≫ s = q ≫ s := by
  rw [Category.assoc, ← Category.assoc s, r, Category.id_comp]

/-- 正規化の像に制限した順逆の射は互いに逆になる。 -/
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

/-- 元の圏での分裂による像の同型。 -/
def splitIso (q : Y ⟶ Q) (s : Q ⟶ Y) (r : s ≫ q = 𝟙 Q) (e : q ≫ s = d)
    (h : d ≫ d = d) : (⟨Y, d, h⟩ : Karoubi C) ≅ (toKaroubi C).obj Q where
  hom := ⟨q, by change d ≫ q ≫ 𝟙 Q = q; rw [← e, Category.comp_id, Category.assoc, r, Category.comp_id]⟩
  inv := ⟨s, by change 𝟙 Q ≫ s ≫ d = s; rw [← e, Category.id_comp, ← Category.assoc, r, Category.id_comp]⟩
  hom_inv_id := Karoubi.hom_ext _ _ e
  inv_hom_id := Karoubi.hom_ext _ _ r

end SHIGURE.Transport.Normalization
