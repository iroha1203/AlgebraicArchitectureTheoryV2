import Formal.SHIGURE.Part3.QuotientsSymmetry.HolonomyLifts
import Formal.SHIGURE.Part5.Transport.LiftReflection
import Formal.SHIGURE.Part5.Transport.LiftTorsor

/-!
# §15.7 末尾　holonomy の可視射影への定理15.8 の適用

## Implementation notes

命題9.14 の変更群は可視成分を保持するので、空の頂点ファイバーも含めて扱える。
全群のときは式 (9.7) の持ち上げをそのまま使う。一般の部分群 Γ は変更群上の条件を
表すので、根での式 (9.9) に加えて定理9.12 の復元後に Γ への所属を課す。
存在だけに移る前にこの対応を全単射にし、定理15.8 の右作用を命題9.14 の右移動と
照合する。これにより右作用を根データ上に別途定義する必要がない。
-/

namespace SHIGURE.Transport.Lifting

open Holonomy
open scoped RightActions

variable {V : Type*} [Quiver V] {R : Law V} {G : Type*} [Group G]
  (X : Model R) (A : Visible R G) {J : Type*} (D : Roots R J)
  (Γ : Subgroup (Change X A))

/-- §15.7・定理15.8 の全群の場合の対応。定義9.10 のモデル、可視作用と指定元から
命題9.14 の `lift_fiber_equivalence` で式 (9.7) の全解とファイバーを同定する。 -/
noncomputable def liftProjectionEquiv (g : G) :
    Lift X A g ≃ Fiber (projection X A) ⊤ g :=
  (lift_fiber_equivalence X A g).choose.trans
    (Equiv.subtypeSubtypeEquivSubtype (fun _ => Subgroup.mem_top _)).symm

/-- 命題9.14・定理15.8 の `liftProjectionEquiv` の計算則。式 (9.7) の持ち上げの
全状態への作用を、各頂点での指定された全単射による評価に簡約する。 -/
@[simp] theorem liftProjectionEquiv_apply {g : G} (a : Lift X A g) (v : V) (z : X.fiber v) :
    (liftProjectionEquiv X A g a).val.val.val.2 ⟨v, z⟩ =
      ⟨A.vertexMap g v, a.atVertex v z⟩ :=
  (lift_fiber_equivalence X A g).choose_spec a v z

/-- §15.7・定理15.8 の適合持ち上げの根表示。定義9.10 の根と経路を用い、
命題9.15 の `fiberRootEquiv` を、復元した変更が指定部分群 Γ に属する範囲に制限する。 -/
noncomputable def projectionRootEquiv (g : G) :
    Fiber (projection X A) Γ g ≃
      {b : RootData X A D g // ((fiberRootEquiv X A D g).symm b).val ∈ Γ} :=
  let E : Fiber (projection X A) Γ g ≃ {a : ChangeFiber X A g // a.val ∈ Γ} :=
    { toFun := fun a => ⟨⟨a.val.val, a.property⟩, a.val.property⟩
      invFun := fun a => ⟨⟨a.val.val, a.property⟩, a.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  E.trans (fiberRootEquiv X A D g).subtypeEquivOfSubtype'

/-- 定理9.12・定理15.8 の二つの対応の整合性。定義9.10 の根を選ぶと、
全群での持ち上げから根表示への合成を、各根への直接の制限に簡約できる。 -/
@[simp] theorem projectionRootEquiv_liftProjectionEquiv {g : G} (a : Lift X A g) :
    (projectionRootEquiv X A D ⊤ g (liftProjectionEquiv X A g a)).val = rootEquiv X A D g a :=
  congrArg (rootEquiv X A D g) ((lift_fiber_equivalence X A g).choose.symm_apply_apply a)

/-- 定理15.8 の存在判定。定義9.10 の指定元と定理15.8 の Γ について、
式 (9.9) を満たし復元後に Γ に属する根データの存在で像への所属を判定する。 -/
theorem mem_map_projection_iff (g : G) :
    g ∈ Γ.map (projection X A) ↔
      ∃ b : RootData X A D g, ((fiberRootEquiv X A D g).symm b).val ∈ Γ :=
  (nonempty_fiber_iff_mem_map _ _ _).symm.trans
    ((projectionRootEquiv X A D Γ g).nonempty_congr.trans nonempty_subtype)

/-- §15.7・定理15.8 の反映判定。定義9.10 のモデルと可視作用、任意の Γ, Δ について
核条件と、Δ に入る全持ち上げ可能元での適合根データの存在を用いる。
像の等号に保存条件も含める。 -/
theorem comap_projection_eq_iff (Δ : Subgroup G) :
    Δ.comap (projection X A) = Γ ↔ Vertical X A ≤ Γ ∧
      ∀ g, (∃ b : RootData X A D g, ((fiberRootEquiv X A D g).symm b).val ∈ Γ) ↔
        g ∈ Δ ∧ Nonempty (Lift X A g) := by
  rw [comap_eq_iff, SetLike.ext_iff]
  refine and_congr Iff.rfl (forall_congr' fun g => ?_)
  rw [mem_map_projection_iff X A D, Subgroup.mem_inf, MonoidHom.range_eq_map,
    ← nonempty_fiber_iff_mem_map, ← (liftProjectionEquiv X A g).nonempty_congr]

/-- 定理15.8 の `projectionRootEquiv` の作用則。適合持ち上げと制限の核の元について、
右作用後の根表示を命題9.14 の垂直変更による右移動の根表示に簡約する。 -/
@[simp] theorem projectionRootEquiv_smul {g : G} (a : Fiber (projection X A) Γ g)
    (k : kernel (projection X A) Γ) :
    (projectionRootEquiv X A D Γ g (a <• k)).val =
      fiberRootEquiv X A D g (rightTranslate X A ⟨a.val.val, a.property⟩
        ⟨k.val.val, k.property⟩) := rfl

/-- §15.7・定理15.8 の右 torsor 分類。式 (9.9) の二組の根データが同じ可視元を覆い、
両方の復元が Γ に属するとき、一方を他方へ移す適合垂直変更が一意に存在する。 -/
theorem existsUnique_rightTranslate_roots {g : G} (b c : RootData X A D g)
    (hb : ((fiberRootEquiv X A D g).symm b).val ∈ Γ)
    (hc : ((fiberRootEquiv X A D g).symm c).val ∈ Γ) :
    ∃! k : kernel (projection X A) Γ,
      rightTranslate X A ((fiberRootEquiv X A D g).symm b) ⟨k.val.val, k.property⟩ =
        (fiberRootEquiv X A D g).symm c := by
  let E := projectionRootEquiv X A D Γ g
  let a := E.symm ⟨b, hb⟩
  let d := E.symm ⟨c, hc⟩
  refine (existsUnique_congr ?_).mp (Fiber.existsUnique_smul_eq a d)
  intro k
  rw [← E.injective.eq_iff, show E d = ⟨c, hc⟩ from E.apply_symm_apply _, Subtype.ext_iff]
  change (projectionRootEquiv X A D Γ g (a <• k)).val = c ↔ _
  rw [projectionRootEquiv_smul, Equiv.apply_eq_iff_eq_symm_apply]
  rfl

end SHIGURE.Transport.Lifting
