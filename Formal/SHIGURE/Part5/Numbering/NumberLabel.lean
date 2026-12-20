import Formal.SHIGURE.Part5.Numbering.NumberMonodromy
import Formal.SHIGURE.Part5.Numbering.NumberDeck

/-!
# 命題D.9・定理16.32　根の幾何ファイバーを添字とする分裂

## Implementation notes

指定成分上で列挙の逆写像を使って根そのものを添字に取る。成分の自己積の各グラフで
番号付けの変化を射の等式にしておけば、局所定数関数の層の遷移を評価するときも同じ添字を使える。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)
  (e : Fin n ≃ Fiber x q) [ConnectedSpace U]

local notation "w₀" => based q n x e
local notation "p₀" => componentMap x (forget q n) w₀

/-- 命題D.9 の番号付けの成分上で、幾何基点の根に対応する枝。 -/
def label (y : Fiber x q) := branch q n x w₀ (e.symm y)

/-- 命題D.9 の枝は基底上の射である。 -/
theorem label_comp (y : Fiber x q) : label q n x e y ≫ q = p₀ :=
  branch_comp q n x w₀ (e.symm y)

/-- 命題D.9 の指定成分での根の切断。 -/
def sheet (y : Fiber x q) := graph p₀ q (label q n x e y) (label_comp q n x e y)

/-- 命題D.9 の各切断の第一射影。 -/
theorem sheet_fst (y : Fiber x q) :
    sheet q n x e y ≫ pullback.fst p₀ q = 𝟙 _ := graph_fst _ _ _ _

/-- 命題D.9 の各切断の第二射影。 -/
theorem sheet_snd (y : Fiber x q) :
    sheet q n x e y ≫ pullback.snd p₀ q = label q n x e y := graph_snd _ _ _ _

/-- 命題D.9 の分裂した各切断は étale 射の切断なので開埋込みである。 -/
instance open_sheet (y : Fiber x q) : IsOpenImmersion (sheet q n x e y) :=
  graph_open _ _ _ _

/-- 命題D.9 の指定成分上の各点で根はちょうど一つの枝に属する。 -/
theorem sheet_partition [IsAlgClosed Ω] :
    ∀ z : ↥(pullback p₀ q), ∃! y, z ∈ Set.range (sheet q n x e y) := by
  letI := finite_fiber x q
  apply graph_partition x p₀ q (label q n x e) (label_comp q n x e)
  intro v
  have h := (entries_bijective q n x e (includePoint x (forget q n) w₀ v)).comp e.symm.bijective
  exact h

/-- 命題D.9 の各グラフ上の遷移。第二の番号で読むと第一の番号では
モノドロミー置換で動いた根に対応する。 -/
theorem deck_label (γ : group q n x e) (y : Fiber x q) :
    deck q n x w₀ γ ≫ label q n x e y = label q n x e (monodromy q n x e γ y) := by
  obtain ⟨i, rfl⟩ := e.surjective y
  rw [monodromy_apply, label, label, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    branch, branch, ← Category.assoc, deck_ι, Category.assoc, rename_entry]

end SHIGURE.Diagnostic.Numbering
