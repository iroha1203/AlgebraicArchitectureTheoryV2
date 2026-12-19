import Formal.SHIGURE.Part5.Diagnostics.GlobalSnake

/-!
# 定理16.25　蛇の列の余核部分

## Implementation notes

式(16.24b) から得る粗側の短完全列を `j, t`、細側を `j', t'` と書く。
比較の可換性を `a, b` とし、局所同型から得る `p` の単射性は左端だけで使う。
式(16.25a) の包含と射影を元の余核上で計算するため、列の分裂を選ばず、
`onLeft_mk` と `onRight_mk` に沿って代表元を追う。
-/

namespace SHIGURE.Diagnostic.Gluing.Global.Snake

variable {k A B C D E F : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    (j : A →ₗ[k] B) (t : B →ₗ[k] C) (j' : D →ₗ[k] E) (t' : E →ₗ[k] F)
    (q : A →ₗ[k] D) (u : B →ₗ[k] E) (p : C →ₗ[k] F)
    (ht : Function.Exact j t) (et : Function.Surjective t)
    (hj' : Function.Injective j') (ht' : Function.Exact j' t') (et' : Function.Surjective t')
    (a : ∀ x, u (j x) = j' (q x)) (b : ∀ x, p (t x) = t' (u x)) (hp : Function.Injective p)

include ht hj' ht' b hp in
/-- 定理16.25 の式(16.25a) の左端。局所同型に由来する `p` の単射性と
両行の完全性で粗側の原像を `j` の像に戻し、細側の `j'` の単射性で元を同定する。 -/
theorem onLeft_injective : Function.Injective (onLeft j j' q u a) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective q.range z
  rw [onLeft_mk, Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨x, hx⟩ := hz
  have htx : t x = 0 := by
    apply hp
    rw [b, hx, map_zero]
    exact (ht' _).mpr ⟨y, rfl⟩
  obtain ⟨w, rfl⟩ := (ht x).mp htx
  exact (Submodule.Quotient.mk_eq_zero q.range).mpr ⟨w, hj' ((a w).symm.trans hx)⟩

include et' in
/-- 定理16.25 の蛇の列の右端。細側の短完全列の全射 `t'` で
余核の代表元を持ち上げ、右の可換正方形が誘導する `onRight` の原像を得る。 -/
theorem onRight_surjective : Function.Surjective (onRight t t' u p b) := by
  intro z
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective p.range z
  obtain ⟨x, rfl⟩ := et' y
  exact ⟨Submodule.Quotient.mk x, onRight_mk t t' u p b x⟩

include et ht' in
/-- 定理16.25 の大域比較の余核での完全性。粗側の `t` の全射性と比較の可換性から
代表元を `u` の像だけ補正し、細側の完全性で `onLeft` の原像を得る。 -/
theorem coker_exact : Function.Exact (onLeft j j' q u a) (onRight t t' u p b) := by
  intro z
  constructor
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective u.range z
    rw [onRight_mk, Submodule.Quotient.mk_eq_zero]
    rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := et c
    have hy : t' (y - u x) = 0 := by rw [map_sub, ← b, hc, sub_self]
    obtain ⟨w, hw⟩ := (ht' _).mp hy
    refine ⟨Submodule.Quotient.mk w, ?_⟩
    rw [onLeft_mk, hw, Submodule.Quotient.mk_sub,
      (Submodule.Quotient.mk_eq_zero u.range).mpr (LinearMap.mem_range_self u x), sub_zero]
  · rintro ⟨w, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective q.range w
    rw [onLeft_mk, onRight_mk, (ht' _).mpr ⟨y, rfl⟩, Submodule.Quotient.mk_zero]

end SHIGURE.Diagnostic.Gluing.Global.Snake
