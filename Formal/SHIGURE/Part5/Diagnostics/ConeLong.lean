import Formal.SHIGURE.Part5.Diagnostics.ConeDelta

/-!
# 第16章 §16.2　写像錐のコホモロジー長完全列

## Implementation notes

Mathlib の短完全列に付随する長完全列ではシフト後のコホモロジーが現れる。
本文の比較射とその核・余核を直接使えるよう、三つの短複体を `shiftH` と
`delta_eq` で移す。元の代表を選ぶ方法を避け、短複体の同型による完全性の保存を使う。
診断複体ではアーベル圏の仮定は係数加群の圏のインスタンスで満たされる。
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  HomologicalComplex CochainComplex

namespace SHIGURE.Diagnostic.Cone

variable {C : Type*} [Category* C]

/-- 第16章 §16.2 の長完全列の次数を同定する補題。元の完全性は `short` から、
二つの可換性はシフトと連結射の同定から得る。合成零も同じ図式から従う。 -/
private theorem exact_of_coordinates [HasZeroMorphisms C] {L : ShortComplex C}
    (hL : L.Exact) {A B M : C} (f : A ⟶ B) (g : B ⟶ M)
    (u : L.X₁ ≅ A) (v : L.X₂ ≅ B) (w : L.X₃ ≅ M)
    (hf : u.hom ≫ f = L.f ≫ v.hom) (hg : v.hom ≫ g = L.g ≫ w.hom) :
    ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).Exact := by
  have hz : f ≫ g = 0 := by
    rw [← cancel_epi u.hom, ← assoc, hf, assoc, hg, ← assoc, L.zero, zero_comp, comp_zero]
  exact ⟨hz, ShortComplex.exact_of_iso (ShortComplex.isoMk u v w hf hg) hL⟩

variable [Abelian C] {D E : CochainComplex C ℤ} (F : D ⟶ E) (n : ℤ)

/-- 第16章 §16.2 の長完全列の `Hⁿ(E)` での完全性。本文のコチェイン写像 `F` の
誘導射を次数 `n - 1` からの連結射と同定し、余核からの単射を得るために使う。 -/
theorem long_exact₁ :
    ∃ h : homologyMap F n ≫ homologyMap (mappingCone.inr F) n = 0,
      (ShortComplex.mk _ _ h).Exact := by
  refine exact_of_coordinates ((short F).homology_exact₁ (n - 1) n (sub_add_cancel n 1))
    _ _ (shiftH D (n - 1) n (sub_add_cancel n 1)) (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (delta_eq F (n - 1) n (sub_add_cancel n 1)).symm.trans (comp_id _).symm
  · exact (id_comp _).trans (comp_id _).symm

/-- 第16章 §16.2 の長完全列の `Hⁿ(Cone(F))` での完全性。本文の包含と正の射影を
持つ `short F` から得た完全性を、射影の行き先を `Hⁿ⁺¹(D)` と同定して移す。 -/
theorem long_exact₂ :
    ∃ h : homologyMap (mappingCone.inr F) n ≫
        (homologyMap (proj F) n ≫ (shiftH D n (n + 1) rfl).hom) = 0,
      (ShortComplex.mk _ _ h).Exact := by
  refine exact_of_coordinates ((short F).homology_exact₂ n)
    _ _ (Iso.refl _) (Iso.refl _) (shiftH D n (n + 1) rfl) ?_ ?_
  · exact (id_comp _).trans (comp_id _).symm
  · exact id_comp _

/-- 第16章 §16.2 の長完全列の `Hⁿ⁺¹(D)` での完全性。本文の写像 `F` が誘導する
次の次数の射を `delta_eq` で取り出し、その核への全射を得るために使う。 -/
theorem long_exact₃ :
    ∃ h : (homologyMap (proj F) n ≫ (shiftH D n (n + 1) rfl).hom) ≫
        homologyMap F (n + 1) = 0,
      (ShortComplex.mk _ _ h).Exact := by
  refine exact_of_coordinates ((short F).homology_exact₃ n (n + 1) rfl)
    _ _ (Iso.refl _) (shiftH D n (n + 1) rfl) (Iso.refl _) ?_ ?_
  · exact id_comp _
  · exact (delta_eq F n (n + 1) rfl).symm.trans (comp_id _).symm

end SHIGURE.Diagnostic.Cone
