import Formal.SHIGURE.Part5.Numbering.NumberFixed

/-!
# 命題D.9・定理16.32　根のモノドロミーと大域切断の全単射

## Implementation notes

任意の列挙に対応する成分を選び、その安定化群の作用を列挙で共役する。
射の集合に大域的な群作用のインスタンスを置くと異なる列挙の比較が曖昧になるため、
置換群への準同型を明示する。固定点への写像は幾何基点での評価そのものとする。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)
  (e : Fin n ≃ Fiber x q)

/-- 命題D.9 の根の列挙に対応する番号付けの点。 -/
def based : Fiber x (forget q n) := (orders q n x e).symm e

/-- 命題D.9 の指定した番号付けの各座標。 -/
theorem entries_based (i : Fin n) : entries q n x (based q n x e) i = e i := by
  rw [← orders_apply q n x e, based, Equiv.apply_symm_apply]

/-- 命題D.9 の番号付けの指定成分を保つ部分群。 -/
abbrev group := stabilizer q n x (based q n x e)

/-- 命題D.9 の根の幾何ファイバーへのモノドロミー作用。 -/
def monodromy : group q n x e →* Equiv.Perm (Fiber x q) where
  toFun γ := e.permCongr γ.val
  map_one' := by ext y : 1; simp
  map_mul' γ δ := by ext y : 1; simp

/-- 命題D.9 で番号と根の作用は列挙によって対応する。 -/
theorem monodromy_apply (γ : group q n x e) (i : Fin n) :
    monodromy q n x e γ (e i) = e (γ.val i) := by simp [monodromy]

/-- 命題D.9 の作用は忠実である。 -/
theorem monodromy_injective : Function.Injective (monodromy q n x e) :=
  fun _ _ h => Subtype.ext (e.permCongr.injective h)

variable [IsAlgClosed Ω] [ConnectedSpace U]

/-- 命題D.9・定理16.32 の幾何基点上の根が大域切断から来るための必要十分条件。
根集合が空の場合も含む。 -/
theorem mem_range_evaluate (y : Fiber x q) :
    y ∈ Set.range (evaluate x q) ↔ ∀ γ : group q n x e, monodromy q n x e γ y = y := by
  obtain ⟨i, rfl⟩ := e.surjective y
  have h := section_iff_fixed q n x (based q n x e) e i
  rw [entries_based] at h
  simp only [monodromy_apply, EmbeddingLike.apply_eq_iff_eq]
  exact h

/-- 命題D.9 の有限 étale 射の切断とモノドロミー固定点との全単射。 -/
def sectionsEquiv :
    Section q ≃ {y : Fiber x q // ∀ γ : group q n x e, monodromy q n x e γ y = y} :=
  Equiv.ofBijective (fun s => ⟨evaluate x q s, (mem_range_evaluate q n x e _).mp ⟨s, rfl⟩⟩)
    ⟨fun _ _ h => evaluate_injective x q (congrArg Subtype.val h), by
      rintro ⟨y, hy⟩
      obtain ⟨s, hs⟩ := (mem_range_evaluate q n x e y).mpr hy
      exact ⟨s, Subtype.ext hs⟩⟩

/-- 命題D.9 の全単射の順写像は基点での値を取る。 -/
theorem sectionsEquiv_apply (s : Section q) :
    (sectionsEquiv q n x e s).val = evaluate x q s := rfl

/-- 定理16.32 後半。大域的な選択が可能なことと固定点の存在の同値。 -/
theorem nonempty_section_iff :
    Nonempty (Section q) ↔ ∃ y : Fiber x q, ∀ γ : group q n x e, monodromy q n x e γ y = y :=
  (sectionsEquiv q n x e).nonempty_congr.trans nonempty_subtype

end SHIGURE.Diagnostic.Numbering
