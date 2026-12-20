import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Separates

/-!
# 定理20.14　全支持を読む定数 Law

## Implementation notes

一点値の式を一つ指定し、定義16.1 で実際に発生するラベルがちょうど一つである
ことを示す。族に値の型の未実現要素まで含めると、幅の条件を検査する際の
ラベルの個数が変わり得る。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
universe r
noncomputable section

variable (k : ℕ)

/-- 定理20.14 の全支持を一つのラベルで読む定数 Law。 -/
def constant : ReadingData.{0,0,0} (Source k) Unit (fun _ => Unit) :=
  pulled (read k) (fun _ _ => ())

/-- 定数 Law は指定した粗い reading に関して十分。 -/
theorem constant_sufficient : Sufficient (constant k).value (read k) := pulled_sufficient _ _

/-- 定理20.14 の定数 Law の唯一の実現ラベル。 -/
def constantLabel : Label (constant k).value := ⟨(), (), (0, false), rfl⟩

/-- 定数 Law の実現ラベルは一点をなす。 -/
def uniqueLabel : Unique (Label (constant k).value) where
  default := constantLabel k
  uniq := by
    rintro ⟨⟨⟩, ⟨⟨⟩, _⟩⟩
    rfl

/-- 定理20.14 の定数 Law の各実現ラベルの値集合は全支持。 -/
theorem constant_set (a : Label (constant k).value) :
    labelSet (constant k).value (read k) (read_surj k) a = Set.univ :=
  Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _

/-- 定数 Law は幅 k で観測するには大きすぎる。 -/
theorem constant_not_width : ¬ Width (read k) (read_surj k) (constant k) k := by
  intro h
  exact h.proper (by rw [card]; exact lt_size k) (constantLabel k) (constant_set k _)

/-- 定数 Law の幅は k を超えるが、全支持の大きさ以下である。 -/
theorem constant_width : Width (read k) (read_surj k) (constant k) (size k) := by
  rw [← card]
  exact width_all _ _ _

/-- 定理20.14 の定数 Law の細かい側での可視グラフは閉路または道の全体。 -/
theorem constant_fine (closed : Bool) (a : Label (constant k).value) :
    ((system k closed).fineInput (constant k) (constant_sufficient k)).visible a =
      fine closed (Set.univ : Set (C k)) := by
  rw [(system k closed).fine_visible]
  change (system k closed).fineCells
    (read k ⁻¹' labelSet (constant k).value (read k) (read_surj k) a) = _
  rw [constant_set]

/-- 定理20.14 の定数 Law の生成された一次診断と全支持の一次コホモロジーの同値。 -/
def constantEquiv (Λ : Type r) [Field Λ] (closed : Bool) :
    ((system k closed).fineInput (constant k) (constant_sufficient k)).H Λ 1 ≃ₗ[Λ]
      ((fine closed (Set.univ : Set (C k))).cochains Λ).homology 1 := by
  letI := uniqueLabel k
  let K := ((system k closed).fineInput (constant k) (constant_sufficient k)).visible
  let g : ((K default).cochains Λ).homology 1 ≃ₗ[Λ]
      ((fine closed (Set.univ : Set (C k))).cochains Λ).homology 1 := by
    have e : K default = fine closed (Set.univ : Set (C k)) := constant_fine k closed _
    rw [e]
  exact ((h1Equiv K Λ).trans
    (LinearEquiv.piUnique Λ (fun i => ↥(((K i).cochains Λ).homology 1)))).trans g

end
end SHIGURE.LawSupport.Cycle
