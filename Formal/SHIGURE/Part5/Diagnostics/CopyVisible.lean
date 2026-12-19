import Formal.SHIGURE.Part5.Diagnostics.CopyBase

/-!
# 例16.23　支持で選ばれる複製面

## Implementation notes

§16.8 の face 単調支持と任意の部分集合 `A` を使う。複製元と新面の支持は等しいので、
面の名前を写すときに定義16.1 の可視性の証明をそのまま使える。
先に可視な旧面の型に新しい名前を加えると、複製元が見えないときにも余分な面が残る。
そこで複製後の可視部分セル系の面を直接使い、複製元が選ばれる場合だけ新面を取り出す。
-/

universe u v
namespace SHIGURE.Diagnostic.Duplicate

variable {K : Cells.{u}} {T : Type v} {U : Support K T}
  (hu : U.FaceMono) (g : K.F) (A : Set T)

/-- 例16.23 の複製後に支持集合 `A` が選ぶ面。可視部分セル系には §16.8 の支持包含を使う。 -/
abbrev SeenFace := ((support U g).visible (mono hu g) A).F

/-- 例16.23 の収縮の面写像。支持の一致により新面を可視な複製元へ送れる。 -/
def project (y : SeenFace hu g A) : (U.visible hu A).F :=
  ⟨Option.getD y.val g, y.property⟩

/-- 例16.23 で支持を変えずに残した旧面の包含。 -/
def includeFace (y : (U.visible hu A).F) : SeenFace hu g A :=
  ⟨some y.val, y.property⟩

/-- 例16.23 の収縮は支持を制限した後も、新しい名前だけを複製元に戻す。 -/
theorem project_val (y : SeenFace hu g A) :
    (project hu g A y).val = Option.getD y.val g := rfl

/-- 例16.23 の包含は任意の可視な旧面に旧名を付ける。 -/
theorem includeFace_val (y : (U.visible hu A).F) :
    (includeFace hu g A y).val = some y.val := rfl

/-- 例16.23 の支持制限と三辺の整合。可視部分セル系にそのまま収縮を適用できる。 -/
theorem visible_eq : (support U g).visible (mono hu g) A =
    faces (U.visible hu A) (project hu g A) := rfl

/-- 例16.23 の収縮は支持による選択にかかわらず旧面を固定する。 -/
theorem left : Function.LeftInverse (project hu g A) (includeFace hu g A) :=
  fun _ => rfl

variable (hg : ∃ t, t ∈ U.f g ∧ t ∈ A)

/-- 例16.23 で複製元が選ばれるとき、同じ支持点によって新面を得る。 -/
def extra : SeenFace hu g A := ⟨none, hg⟩

/-- 例16.23 の新面の名前。複製元の可視性を表す証明の選択に依存しない。 -/
theorem extra_val : (extra hu g A hg).val = none := rfl

/-- 例16.23 で選ばれた複製元が新面の収縮先となる。 -/
theorem project_extra : project hu g A (extra hu g A hg) = ⟨g, hg⟩ := rfl

/-- 例16.23 で複製元が見えるとき、新面は旧面の包含像から外れる。 -/
theorem extra_not_mem : extra hu g A hg ∉ Set.range (includeFace hu g A) := by
  rintro ⟨y, e⟩
  exact Option.some_ne_none y.val (congrArg Subtype.val e)

/-- 例16.23 の可視な面を直和分解で使う二種類の名前に分ける。 -/
theorem cases_extra (y : SeenFace hu g A) :
    y = extra hu g A hg ∨ y ∈ Set.range (includeFace hu g A) := by
  rcases y with ⟨_ | f, hy⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨f, hy⟩, rfl⟩

/-- 例16.23 で複製元が選ばれない場合、可視な面はすべて旧面であり収縮は全単射となる。 -/
theorem project_bijective (h : ¬ ∃ t, t ∈ U.f g ∧ t ∈ A) :
    Function.Bijective (project hu g A) := by
  have inv : Function.LeftInverse (includeFace hu g A) (project hu g A) := by
    rintro ⟨_ | f, hy⟩
    · exact (h hy).elim
    · rfl
  exact ⟨inv.injective, (left hu g A).surjective⟩

end SHIGURE.Diagnostic.Duplicate
