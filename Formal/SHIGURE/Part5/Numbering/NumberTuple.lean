import Formal.SHIGURE.Part5.Numbering.NumberOpen

/-!
# 命題D.9・定理16.32　基点上の相異なる組と添字付きの根

## Implementation notes

射としての根の組を相対直積への射にまとめ、基点のスペクトラムが一点であることを使って
相異性の開部分への因数分解を得る。添字数と根の総数の一致はまだ使わない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)

/-- 命題D.9 の幾何基点上での番号ごとの根。 -/
def entries (w : Fiber x (forget q n)) (i : Fin n) : Fiber x q :=
  push x _ (entry q n i) (entry_comp q n i) w

/-- 命題D.9 の相異性の開部分に入ることから、添字ごとの根は互いに異なる。 -/
theorem entries_injective (w : Fiber x (forget q n)) : Function.Injective (entries q n x w) := by
  have h : (w.val ≫ (locus q n).ι) (IsLocalRing.closedPoint Ω) ∈ distinct q n := by
    rw [← range_locus]
    exact ⟨_, rfl⟩
  intro i j e
  apply (point_mem_distinct q n _).mp h
  simp only [Category.assoc]
  exact congrArg Subtype.val e

/-- 命題D.9 の単射な根の族が定める開部分への持ち上げ条件。 -/
private theorem range_lift {v : Fin n → Fiber x q} (hv : Function.Injective v) :
    Set.range (lift q n x (fun i => (v i).val) (fun i => (v i).property)) ⊆
      Set.range (locus q n).ι := by
  rw [range_locus]
  rintro _ ⟨z, rfl⟩
  rw [Subsingleton.elim z (IsLocalRing.closedPoint Ω), point_mem_distinct]
  intro i j e
  apply hv
  apply Subtype.ext
  simpa only [lift_coordinate] using e

/-- 命題D.9 で番号ごとに異なる根を指定して得る幾何点。 -/
def tuple {v : Fin n → Fiber x q} (hv : Function.Injective v) : Fiber x (forget q n) :=
  ⟨IsOpenImmersion.lift (locus q n).ι _ (range_lift q n x hv), by
    rw [forget, ← Category.assoc, IsOpenImmersion.lift_fac, lift_projection]⟩

/-- 命題D.9 の相異なる組への持ち上げは元の根を各座標で復元する。 -/
theorem entries_tuple {v : Fin n → Fiber x q} (hv : Function.Injective v) (i : Fin n) :
    entries q n x (tuple q n x hv) i = v i := by
  apply Subtype.ext
  change IsOpenImmersion.lift (locus q n).ι _ (range_lift q n x hv) ≫
    (locus q n).ι ≫ coordinate q n i = _
  rw [← Category.assoc, IsOpenImmersion.lift_fac, lift_coordinate]

/-- 命題D.9 の組への射は基底と各座標で決まる。空の組でも成立する。 -/
theorem tuple_ext {f g : T ⟶ tuples q n} (e : f ≫ forget q n = g ≫ forget q n)
    (c : ∀ i, f ≫ entry q n i = g ≫ entry q n i) : f = g := by
  apply (cancel_mono (locus q n).ι).mp
  apply hom_ext q n
  · rw [Category.assoc, Category.assoc]
    exact e
  · intro i
    rw [Category.assoc, Category.assoc]
    exact c i

/-- 命題D.9 の相異なる根の組を全ての成分で比較する。 -/
theorem entries_ext {y z : Fiber x (forget q n)}
    (e : ∀ i, entries q n x y i = entries q n x z i) : y = z :=
  Subtype.ext (tuple_ext q n (y.property.trans z.property.symm)
    (fun i => congrArg Subtype.val (e i)))

end SHIGURE.Diagnostic.Numbering
