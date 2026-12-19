import Formal.SHIGURE.Part5.Diagnostics.CoverCellsExample
import Formal.SHIGURE.Part5.Diagnostics.TuplesRoot

/-!
# 補題16.26　同じ頂点集合を持つ二つの Source

## Implementation notes

同じ二頂点を持つ二つの成分の片方だけに非定数関数を入れる。Source の区別と閉条件を独立に検査し、三回同じ頂点を使う面で閉条件の破れも検出する。
-/

noncomputable section
namespace SHIGURE.Diagnostic.SourceTuples

/-- 補題16.26 の検査用の頂点関数。第一の Source にのみ非零値を置く。 -/
def potential : Vertices (fun _ : Bool => Bool) ℤ :=
  DirectSum.of (fun _ : Bool => Bool → ℤ) false (fun x => if x then 1 else 0)

/-- 補題16.26 の同じ二頂点上でも異なる Source の差は別々に読まれる。 -/
theorem separated :
    d₀ _ ℤ potential false (false,true) = 1 ∧ d₀ _ ℤ potential true (false,true) = 0 := by
  rw [d₀_apply,d₀_apply,potential,DirectSum.of_eq_same,DirectSum.of_eq_of_ne _ _ _ (by decide : true ≠ false)]
  exact ⟨by decide,by decide⟩

/-- 補題16.26 の非零の差は閉じ、根からの明示式で回収される。 -/
theorem recover_potential :
    let z := d₀ _ ℤ potential
    d₁ _ ℤ z = 0 ∧ d₀ _ ℤ (primitive _ ℤ z) = z := by
  intro z
  have h : d₁ _ ℤ z = 0 := DFunLike.congr_fun (square _ ℤ) potential
  exact ⟨h,d₀_primitive _ ℤ z h⟩

/-- 補題16.26 の閉条件は同じ頂点を三度使う面でも必要。 -/
theorem repetition_fails :
    let z : Edges (fun _ : Bool => Bool) ℤ :=
      DirectSum.of (fun _ : Bool => Bool × Bool → ℤ) false (fun _ => 1)
    d₁ _ ℤ z ≠ 0 := by
  intro z h
  have e : d₁ _ ℤ z false (true,true,true) = 0 := by rw [h]; rfl
  rw [d₁_apply,sub_self,zero_add] at e
  dsimp only [z] at e
  rw [DirectSum.of_eq_same] at e
  exact one_ne_zero e

/-- 補題16.26 の全成分が空の場合。Source の総数は無限でもよい。 -/
theorem empty_components (x : (complex (fun _ : ℕ => Empty) ℤ).homology 1) : x = 0 :=
  h_one_zero _ ℤ x

/-- 補題16.26 の Source 座標と定義16.1 のラベル座標の違い。
二被覆の読み出しに同じ全組生成規則を与えると、上の閉元は
Law 値ラベルと二頂点だけを引数とする関数では表せない。 -/
theorem not_label_coordinate :
    let labelOf : Bool → Label CoverExample.data.value :=
      fun s => ⟨(), CoverExample.data.value () s, s, rfl⟩
    ¬ ∃ f : Label CoverExample.data.value → Bool × Bool → ℤ,
      ∀ s e, d₀ _ ℤ potential s e = f (labelOf s) e := by
  intro labelOf
  rintro ⟨f,h⟩
  have e : labelOf false = labelOf true :=
    congrArg (fun v : Set.range (CoverExample.data.value ()) =>
      (⟨(),v⟩ : Label CoverExample.data.value))
      (Subtype.ext ((CoverExample.value_eq false).trans (CoverExample.value_eq true).symm))
  have p := separated
  rw [h,h,e] at p
  exact one_ne_zero (p.1.symm.trans p.2)

end SHIGURE.Diagnostic.SourceTuples
