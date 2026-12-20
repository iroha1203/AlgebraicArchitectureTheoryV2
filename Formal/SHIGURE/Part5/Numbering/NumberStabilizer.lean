import Formal.SHIGURE.Part5.Numbering.NumberMove

/-!
# 命題D.9・定理16.32　番号付けの連結成分を保つ置換群

## Implementation notes

番号付けの右作用から逆像で部分集合への左作用を作り、mathlib の
`MulAction.stabilizer` を使って本文の部分群 Γ を得る。基点そのものを固定すると
単純推移性により自明群しか得られないので、固定する対象は基点を含む連結成分とする。
成分の保存の判定には自己同型の台空間の同相だけを使い、基底の連結性も
基点の係数体の代数閉性も要しない。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

/-- 命題D.9 の `stabilizer` の判定を支える位相補題。同相の各ファイバーは
一点なので、像の点を含む連結成分の逆像は元の点を含む連結成分に等しい。 -/
private theorem preimage_component_iff {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ X) (z : X) :
    e ⁻¹' connectedComponent z = connectedComponent z ↔ e z ∈ connectedComponent z := by
  constructor
  · intro h
    change z ∈ e ⁻¹' connectedComponent z
    rw [h]
    exact mem_connectedComponent
  · intro h
    refine (congrArg (Set.preimage e) (connectedComponent_eq h)).trans ?_
    apply e.isQuotientMap.preimage_connectedComponent
    intro y
    rw [← e.image_symm, Set.image_singleton]
    exact isConnected_singleton

variable {U R : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)
  (w : Fiber x (forget q n))

/-- 命題D.9 の部分群 Γ。有限 étale 射の番号付けの右作用に対して、
基点上で選んだ番号付け `w` を含む連結成分を保つ置換からなる。 -/
def stabilizer : Subgroup (Equiv.Perm (Fin n)) :=
  letI : MulAction (Equiv.Perm (Fin n)) (Set (tuples q n)) := {
    smul σ S := rename q n σ ⁻¹' S
    one_smul S := by
      change rename q n 1 ⁻¹' S = S
      rw [rename_one]
      rfl
    mul_smul σ τ S := by
      change rename q n (σ * τ) ⁻¹' S = rename q n σ ⁻¹' (rename q n τ ⁻¹' S)
      rw [rename_mul]
      rfl }
  MulAction.stabilizer (Equiv.Perm (Fin n)) (connectedComponent (w.val (IsLocalRing.closedPoint Ω)))

/-- 命題D.9 の有限 étale 射で選んだ番号付けの `stabilizer` を、
スキーム上の並べ替えによる連結成分の逆像で判定する。 -/
theorem mem_stabilizer_iff_preimage (σ : Equiv.Perm (Fin n)) :
    σ ∈ stabilizer q n x w ↔
      rename q n σ ⁻¹' connectedComponent (w.val (IsLocalRing.closedPoint Ω)) =
        connectedComponent (w.val (IsLocalRing.closedPoint Ω)) := Iff.rfl

/-- 命題D.9 の `stabilizer` の基点による判定。有限 étale 射の番号付けの
並べ替えが自己同型なので、基点上の `w` の移動先を調べればよい。 -/
theorem mem_stabilizer_iff (σ : Equiv.Perm (Fin n)) :
    σ ∈ stabilizer q n x w ↔
      (act q n x w σ).val (IsLocalRing.closedPoint Ω) ∈
        connectedComponent (w.val (IsLocalRing.closedPoint Ω)) := by
  rw [mem_stabilizer_iff_preimage]
  exact preimage_component_iff (Scheme.homeoOfIso (renameIso q n σ))
    (w.val (IsLocalRing.closedPoint Ω))

end SHIGURE.Diagnostic.Numbering
