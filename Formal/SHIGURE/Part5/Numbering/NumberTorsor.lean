import Formal.SHIGURE.Part5.Numbering.NumberMove
import Formal.SHIGURE.Part5.Numbering.NumberGraph

/-!
# 命題D.9・定理16.32　番号付け被覆上での根と自己積の分裂

## Implementation notes

グラフは開かつ閉な埋め込みなので、固定した幾何ファイバーでの全単射が
スキーム上での互いに素な分解を与える。零個の根に対しても対称群は自明群となる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)
  (e : Fin n ≃ Fiber x q)

variable [IsAlgClosed Ω] [ConnectedSpace U]

include e in
/-- 命題D.9 の番号付けのスキーム上では全ての根が各座標の切断に分裂する。
各グラフの第一射影は `graph_fst` により恒等射。 -/
theorem split :
    ∀ z : ↥(pullback (forget q n) q), ∃! i : Fin n,
      z ∈ Set.range (graph (forget q n) q (entry q n i) (entry_comp q n i)) :=
  graph_partition x (forget q n) q (entry q n) (entry_comp q n)
    (entries_bijective q n x e)

include e in
/-- 命題D.9 の対称群 torsor のグラフ分解。有限 étale 全射の自己積は
`rename` の各置換のグラフの開かつ閉な互いに素な和である。 -/
theorem torsor :
    ∀ z : ↥(pullback (forget q n) (forget q n)), ∃! σ : Equiv.Perm (Fin n),
      z ∈ Set.range (graph (forget q n) (forget q n) (rename q n σ) (rename_forget q n σ)) :=
  graph_partition x (forget q n) (forget q n) (rename q n) (rename_forget q n)
    (fun w => (shifts q n x e w).bijective)

end SHIGURE.Diagnostic.Numbering
