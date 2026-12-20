import Formal.SHIGURE.Part5.Geometry.JumpVisible
import Formal.SHIGURE.Part5.Geometry.JumpMap
import Formal.SHIGURE.Part5.Geometry.JumpCokernel
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedTorsor

/-!
# 例16.11　二辺の道と一辺の合流で生じる一次類

## Implementation notes

命題16.10 の交差にある二頂点の順を 0, 2 とする。零次類の代表は負の次数の
消滅で一意に決まるので、定理16.20 の `Specified.zeroEquiv` でその二座標を読む。
連結射に一周和を続けると二座標から係数環への全射を得る。体上の次元計算を
使わず、定数類が核に入ることからこの全射の核が対角であることを示す。
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex SHIGURE.Diagnostic.Gluing
noncomputable section
namespace SHIGURE.Diagnostic.Jump

section Intersection
variable {K : Cells} {T : Type*} (P : Area K T Unit)
    (e : Bool ≃ (P.cells ()).V) (h : IsEmpty (P.cells ()).E)
    (Λ : Type*) [CommRing Λ]

/-- 例16.11 の交差の零次類を計算する補助同型。二頂点だけで辺のない
セル系では任意の二つの値が閉元を一意に定める。 -/
private def endsEquiv : LinearMap.ker (Family.d0 P.cells Λ) ≃ₗ[Λ] Λ × Λ where
  toFun x := (x.val () (e false), x.val () (e true))
  invFun y := ⟨fun _ v => if e.symm v then y.2 else y.1, by
    apply LinearMap.mem_ker.mpr
    funext i a
    exact (h.false a).elim⟩
  left_inv x := by
    apply Subtype.ext
    funext i v
    obtain ⟨c, rfl⟩ := e.surjective v
    cases c <;> simp
  right_inv y := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 例16.11 の二点交差で負の項が消えることを使い、零次類を頂点値で表す。 -/
private def twoPointEquiv : (P.complex Λ).homology 0 ≃ₗ[Λ] Λ × Λ :=
  (Specified.zeroEquiv (P.complex Λ)
    (P.isZero_X Λ (-1) (by decide) (by decide) (by decide))).symm.trans (endsEquiv P e h Λ)

/-- 例16.11 の二点交差で `twoPointEquiv` が零次閉元を読む順序。 -/
private theorem twoPointEquiv_classOf (x : LinearMap.ker ((P.complex Λ).d 0 1).hom) :
    twoPointEquiv P e h Λ (classOf (P.complex Λ) 0 x) =
      (x.val () (e false), x.val () (e true)) := by
  rw [twoPointEquiv, LinearEquiv.trans_apply, ← Specified.zeroEquiv_apply (P.complex Λ)
    (P.isZero_X Λ (-1) (by decide) (by decide) (by decide)), LinearEquiv.symm_apply_apply]
  rfl

/-- 例16.11 の対角像計算用。定義16.1 の定数頂点関数は全ての辺で端点差が消える。 -/
private def constantSection (a : Λ) : LinearMap.ker ((P.complex Λ).d 0 1).hom :=
  ⟨fun _ _ => a, by
    change Family.d0 P.cells Λ (fun _ _ => a) = 0
    funext i j
    rw [Family.d0_apply, Cells.d0_apply, sub_self]
    rfl⟩

/-- 例16.11 の二点交差で、第一領域の定数類を命題16.10 の差制限で送る。 -/
private theorem diag_mem (A B : Set T) (v : Bool ≃ ((P.meet A B).cells ()).V)
    (he : IsEmpty ((P.meet A B).cells ()).E) (a : Λ) :
    (twoPointEquiv (P.meet A B) v he Λ).symm (a, a) ∈
      LinearMap.range (P.toMeet Λ A B 0).hom := by
  let x := classOf ((P.part A).complex Λ) 0 (constantSection (P.part A) Λ a)
  let ι : ((P.part A).complex Λ).homology 0 ⟶
      ((P.part A).complex Λ).homology 0 ⊞ ((P.part B).complex Λ).homology 0 := biprod.inl
  refine ⟨ι x, ?_⟩
  change (P.toMeet Λ A B 0) (ι x) = _
  unfold ι
  rw [← ModuleCat.comp_apply, Area.toMeet_eq, biprod.inl_desc]
  apply (twoPointEquiv (P.meet A B) v he Λ).eq_symm_apply.mpr
  refine (congrArg (twoPointEquiv (P.meet A B) v he Λ)
    (homologyMap_classOf (P.fstRes Λ A B) 0 (constantSection (P.part A) Λ a))).trans ?_
  erw [twoPointEquiv_classOf, mapCocycle_val, Area.fstRes_eq]
  let y (c : Bool) : ((P.part A).cells ()).V := ⟨(v c).val,
    ((Area.meet_iff (P.support.v (v c).val) A B (P.values ())).mp (v c).property).1⟩
  apply Prod.ext
  · exact Area.map_zero_apply _ _ _ _ _ _ _ _ _ (y false) rfl
  · exact Area.map_zero_apply _ _ _ _ _ _ _ _ _ (y true) rfl

/-- 例16.11 の二点交差のための補題。定義16.1 の可換環への全射が対角を消すとき、
二座標の差に掛かる係数は単元となる。 -/
private theorem ker_diagonal (f : Λ × Λ →ₗ[Λ] Λ) (hf : Function.Surjective f)
    (hd : ∀ a, f (a, a) = 0) (z : Λ × Λ) : f z = 0 ↔ z.1 = z.2 := by
  have eval (x : Λ × Λ) : f x = (x.1 - x.2) * f (1, 0) := by
    have hx : (x.1 - x.2) • ((1, 0) : Λ × Λ) + (x.2, x.2) = x :=
      Prod.ext (by simp) (by simp)
    exact (congrArg f hx).symm.trans (by rw [map_add, hd, add_zero, map_smul, smul_eq_mul])
  obtain ⟨w, hw⟩ := hf 1
  rw [eval] at hw
  rw [eval, ← sub_eq_zero (a := z.1) (b := z.2)]
  constructor
  · intro hz
    calc
      z.1 - z.2 = (z.1 - z.2) * ((w.1 - w.2) * f (1, 0)) := by rw [hw, mul_one]
      _ = 0 := by rw [mul_left_comm, hz, mul_zero]
  · intro hz
    rw [hz, zero_mul]

end Intersection

variable {W : Type*} [Zero W] (t : W) (ht : t ≠ 0) (Λ : Type*) [CommRing Λ]

local notation "A" => riseRegion t false
local notation "B" => riseRegion t true
local notation "M" => Area.meet (riseArea t) A B

include ht in
/-- 例16.11 の非零点で、二辺の道と残る一辺はそれぞれ一周できず、一次類が消える。 -/
theorem subsingleton_rise_part (c : Bool) :
    Subsingleton ((((riseArea t).part (riseRegion t c)).complex Λ).homology 1) :=
  subsingleton_of_not_full _ _ fun _ => not_full_rise_part t ht c

/-- 例16.11 の非零点からの合流で、命題16.10 の零次差制限の余核を
連結射と合流後の三角形での一周和により係数環と同定する。 -/
def riseCokernelEquiv :
    (((M).complex Λ).homology 0 ⧸ LinearMap.range ((riseArea t).toMeet Λ A B 0).hom) ≃ₗ[Λ] Λ :=
  (cokernelEquiv (riseArea t) Λ A B (subsingleton_rise_part t ht Λ false)
    (subsingleton_rise_part t ht Λ true)).trans (unitPeriodEquiv _ Λ (full_rise_union t ht))

/-- 例16.11 の非零点で、`riseCokernelEquiv` は各剰余類を連結像の周期に送る。 -/
theorem riseCokernelEquiv_mk (z : ((M).complex Λ).homology 0) :
    riseCokernelEquiv t ht Λ (Submodule.Quotient.mk z) =
      unitPeriodEquiv _ Λ (full_rise_union t ht) (((riseArea t).delta Λ A B 0).hom z) := rfl

/-- 例16.11 の非零点で、交差の零次コホモロジーを二つの端点の値で表す。 -/
def riseMeetZeroEquiv : ((M).complex Λ).homology 0 ≃ₗ[Λ] Λ × Λ :=
  twoPointEquiv _ (riseMeetEquiv t ht) (isEmpty_rise_meet_edge t ht) Λ

/-- 例16.11 の非零点で、`riseMeetZeroEquiv` は閉元を頂点 0, 2 の順に読む。 -/
theorem riseMeetZeroEquiv_classOf (x : LinearMap.ker (((M).complex Λ).d 0 1).hom) :
    riseMeetZeroEquiv t ht Λ (classOf ((M).complex Λ) 0 x) =
      (x.val () (riseMeetEquiv t ht false), x.val () (riseMeetEquiv t ht true)) :=
  twoPointEquiv_classOf _ _ _ _ x

/-- 例16.11 の非零点では、交差の二頂点で値の一致する零次類がちょうど
命題16.10 の差制限の像をなす。診断係数には定義16.1 の可換環を使う。 -/
theorem mem_range_rise_toMeet_iff (z : ((M).complex Λ).homology 0) :
    z ∈ LinearMap.range ((riseArea t).toMeet Λ A B 0).hom ↔
      (riseMeetZeroEquiv t ht Λ z).1 = (riseMeetZeroEquiv t ht Λ z).2 := by
  let N := LinearMap.range ((riseArea t).toMeet Λ A B 0).hom
  let e := riseMeetZeroEquiv t ht Λ
  let q := riseCokernelEquiv t ht Λ
  let f := q.toLinearMap.comp (N.mkQ.comp e.symm.toLinearMap)
  have hf : Function.Surjective f :=
    q.surjective.comp (N.mkQ_surjective.comp e.symm.surjective)
  have h (v : Λ × Λ) : f v = 0 ↔ e.symm v ∈ N := by
    change q (Submodule.Quotient.mk (e.symm v)) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  have hd (a : Λ) : f (a, a) = 0 :=
    (h _).mpr (diag_mem (riseArea t) Λ A B (riseMeetEquiv t ht) (isEmpty_rise_meet_edge t ht) a)
  have eq := (h (e z)).symm.trans (ker_diagonal Λ f hf hd (e z))
  rw [LinearEquiv.symm_apply_apply] at eq
  exact eq

include ht in
/-- 例16.11 の非零点で、診断係数環が非自明なら二つの端点の値を区別でき、
零次差制限は全射にならない。 -/
theorem not_surjective_rise_toMeet [Nontrivial Λ] :
    ¬ Function.Surjective ((riseArea t).toMeet Λ A B 0).hom := by
  intro hs
  have h := (mem_range_rise_toMeet_iff t ht Λ _).mp
    (hs ((riseMeetZeroEquiv t ht Λ).symm (0, 1)))
  rw [LinearEquiv.apply_symm_apply] at h
  exact zero_ne_one h

end SHIGURE.Diagnostic.Jump
