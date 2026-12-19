import Formal.SHIGURE.Part5.Transport.MarkedGroupExample
import Formal.SHIGURE.Part5.Transport.MarkedPreserve
import Formal.SHIGURE.Part5.Transport.LiftTorsor

/-!
# 例15.9　定値冪等射での反映の失敗と二つの持ち上げ

## Implementation notes

定義15.7 の実際の中心化群で、0 を固定する置換を 1 と 2 の行き先から分類する。
二点集合で持ち上げを代用すると、定理15.8 の核による右作用との同定が別に必要になる。
そこで二つの対は最初から同定理のファイバーの元とし、交換を与える核の元も Γ 内で作る。
-/

open CategoryTheory CategoryTheory.Idempotents
open scoped RightActions

noncomputable section
namespace SHIGURE.Transport.Normalization.Marked.Triple

/-- 例15.9 第一例の反映の失敗。定理15.8 の核の包含を片側交換が破る。 -/
theorem not_reflects :
    (observed comparison).comap (project comparison) ≠ compatible comparison := by
  intro h
  exact fails (((Lifting.comap_eq_iff _ _ _).mp h).1 in_kernel)

/-- 例15.9 第一例の像は一点。Karoubi 射を終域の定値冪等射で圧縮しても変わらない。 -/
theorem image_aut_eq_one (a : Aut zero.point) : a = 1 := by
  apply Iso.ext
  apply Karoubi.hom_ext
  exact (Karoubi.comp_p a.hom).symm

/-- 例15.9 第一例の両端で像の変更は必ず恒等。定義15.7 の Q 全体について成り立つ。 -/
theorem image_eq_one (q : Q comparison) : q = 1 :=
  Prod.ext (image_aut_eq_one q.1) (image_aut_eq_one q.2)

/-- 例15.9 第一例での持ち上げ可能性。Δ の任意の変更は恒等対から得られる。 -/
theorem projectCompatible_surjective : Function.Surjective (projectCompatible comparison) := by
  intro δ
  exact ⟨1, (map_one _).trans (Subtype.ext (image_eq_one δ.val).symm)⟩

/-- 例15.9 第一例の中心化群の分類。冪等射との可換性から 0 の固定が従い、
自己同型の単射性により残りの二点の行き先が決まる。 -/
theorem central_eq_one_or_tau (a : central zero) : a = 1 ∨ a = tau := by
  let f : Fin 3 → Fin 3 := a.val.hom
  have h0 : f 0 = 0 := congrFun ((mem_central zero a.val).mp a.property).symm (0 : Fin 3)
  have hinj : Function.Injective f := by
    apply Function.LeftInverse.injective (g := (show Fin 3 → Fin 3 from a.val.inv))
    exact fun i => congrFun a.val.hom_inv_id i
  have remaining : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j →
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by decide
  have determine (b : central zero)
      (hb : f 0 = b.val.hom (0 : Fin 3))
      (h1 : f 1 = b.val.hom (1 : Fin 3)) (h2 : f 2 = b.val.hom (2 : Fin 3)) : a = b := by
    apply Subtype.ext
    apply Iso.ext
    change f = (show Fin 3 → Fin 3 from b.val.hom)
    funext i
    have points : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases points i with rfl | rfl | rfl
    · exact hb
    · exact h1
    · exact h2
  rcases remaining (f 1) (f 2)
    (fun e => (by decide : (1 : Fin 3) ≠ 0) (hinj (e.trans h0.symm)))
    (fun e => (by decide : (2 : Fin 3) ≠ 0) (hinj (e.trans h0.symm)))
    (hinj.ne (by decide)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (determine 1 h0 h1 h2)
  · exact Or.inr (determine tau h0 h1 h2)

/-- 例15.9 第一例の恒等比較に対する Γ の計算。適合条件は左右の一致を強制する。 -/
theorem compatible_eq_one_or_both (g : compatible comparison) :
    g.val = 1 ∨ g.val = (tau, tau) := by
  have h := (mem_compatible comparison g.val).mp g.property
  have heq : g.val.1 = g.val.2 := Subtype.ext (Iso.ext
    ((Category.comp_id g.val.1.val.hom).symm.trans (h.trans (Category.id_comp g.val.2.val.hom))))
  rcases central_eq_one_or_tau g.val.1 with e | e
  · exact Or.inl (Prod.ext e (heq.symm.trans e))
  · exact Or.inr (Prod.ext e (heq.symm.trans e))

/-- 例15.9 の恒等対 (1,1) を定理15.8 の基点に取る。像の等式は準同型の単位律。 -/
def identityLift : Lifting.Fiber (project comparison) (compatible comparison) 1 :=
  ⟨1, map_one _⟩

/-- 例15.9 の同時交換 (τ,τ) の適合性は `both`、像の等式は一点像から従う。 -/
def swapLift : Lifting.Fiber (project comparison) (compatible comparison) 1 :=
  ⟨⟨(tau, tau), both⟩, image_eq_one _⟩

/-- 例15.9 第一例の二つの持ち上げは相異なる。一致すれば片側交換も恒等対になる。 -/
theorem identityLift_ne_swapLift : identityLift ≠ swapLift := by
  intro h
  have e : (1 : central zero) = tau := congrArg (fun x => x.val.val.1) h
  apply fails
  rw [← e]
  exact (compatible comparison).one_mem

/-- 例15.9 第一例の恒等変更の持ち上げを尽くす。定理15.8 のファイバーの
任意の元に対し、元の比較への適合性から二つの対のいずれかを得る。 -/
theorem lift_eq_identity_or_swap (γ : Lifting.Fiber (project comparison) (compatible comparison) 1) :
    γ = identityLift ∨ γ = swapLift := by
  rcases compatible_eq_one_or_both γ.val with e | e
  · exact Or.inl (Subtype.ext (Subtype.ext e))
  · exact Or.inr (Subtype.ext (Subtype.ext e))

/-- 例15.9 の同時交換は恒等変更を持ち上げるので、定理15.8 の核 L の元になる。 -/
def swapKernel : Lifting.kernel (project comparison) (compatible comparison) :=
  ⟨swapLift.val, (Lifting.mem_kernel _ _ _).mpr swapLift.property⟩

/-- 例15.9 第一例で定理15.8 の右作用を計算する。同じ核の元で二つの持ち上げを
互いに移せるのは τ が二度で恒等に戻るため。 -/
theorem swapKernel_interchanges :
    identityLift <• swapKernel = swapLift ∧ swapLift <• swapKernel = identityLift := by
  have h : tau * tau = 1 := by
    apply Subtype.ext
    apply Iso.ext
    exact congrArg (fun a : zero ⟶ zero => a.f) swap_twice
  constructor
  · exact Subtype.ext (one_mul swapKernel.val)
  · exact Subtype.ext (Subtype.ext (Prod.ext h h))

end SHIGURE.Transport.Normalization.Marked.Triple
