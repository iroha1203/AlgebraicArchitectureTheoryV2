import Formal.SHIGURE.Part5.Transport.TagAction

/-!
# 例15.13　冪等な成分族と自然性

## Implementation notes

一対象圏からの関手なので、成分を一つの意味射で指定できる。生成元との可換性だけを
自然性の定義に採用すると、全ての射についての検査が隠れる。そこで mathlib の
`SingleObj.natTrans` で自然変換を構成し、生成元に関する判定を同値定理として導く。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Tag

/-- 例15.13 の変更を区別する補題。具体的な矢で示した `not_commute` から従う。 -/
theorem h_ne_id : h ≠ 𝟙 model := by
  intro e
  apply not_commute
  rw [e, Category.comp_id, Category.id_comp]

/-- 例15.13 の関手の射に対する API。本文の二元群の全ての射を `cases_changes` で調べる。 -/
theorem diagram_map_cases {i j : SingleObj Changes} (a : i ⟶ j) :
    diagram.map a = 𝟙 model ∨ diagram.map a = h := by
  change action a = 𝟙 model ∨ action a = h
  change Changes at a
  rcases cases_changes a with rfl | rfl
  · exact Or.inl action.map_one
  · exact Or.inr diagram_change

/-- 例15.13 の関手で構成15.6の可換式を判定する補題。成分候補は任意の意味自己射で、
必要性は `diagram_change`、十分性は `diagram_map_cases` による。 -/
theorem exists_natTrans_iff (f : model ⟶ model) :
    (∃ η : diagram ⟶ diagram, ∀ j, η.app j = f) ↔ f ≫ h = h ≫ f := by
  constructor
  · rintro ⟨η, he⟩
    have eq := η.naturality (SingleObj.toEnd Changes (Multiplicative.ofAdd 1))
    rw [he, diagram_change] at eq
    exact eq.symm
  · intro eq
    refine ⟨SingleObj.natTrans f ?_, fun _ => rfl⟩
    intro a
    change diagram.map (SingleObj.toEnd Changes a) ≫ f =
      f ≫ diagram.map (SingleObj.toEnd Changes a)
    rcases diagram_map_cases (SingleObj.toEnd Changes a) with e | e <;> rw [e]
    · exact (Category.id_comp f).trans (Category.comp_id f).symm
    · exact eq.symm

/-- 例15.13 の指定成分は各対象で冪等。本文の一対象圏の全成分に `d_idem` を適用する。 -/
theorem d_pointwise_idempotent : ∀ j : SingleObj Changes,
    (d : diagram.obj j ⟶ diagram.obj j) ≫ d = d :=
  fun _ => d_idem

/-- 例15.13 の主張。矢 `sample` での計算による `not_commute` が自然性を妨げる。 -/
theorem not_exists_natTrans_d : ¬ ∃ η : diagram ⟶ diagram, ∀ j, η.app j = d :=
  mt (exists_natTrans_iff d).mp not_commute

/-- 例15.13 の同じ関手での肯定例。本文の変更自身は自分と可換なので自然な成分になる。 -/
theorem exists_natTrans_h : ∃ η : diagram ⟶ diagram, ∀ j, η.app j = h :=
  (exists_natTrans_iff h).mpr rfl

end SHIGURE.Transport.Tag
