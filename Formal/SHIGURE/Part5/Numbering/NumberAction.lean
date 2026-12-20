import Formal.SHIGURE.Part5.Numbering.NumberTuple

/-!
# 命題D.9・定理16.32　相異なる根の組への対称群の右作用

## Implementation notes

番号付けへの右作用を添字の置換による前合成で定める。幾何基点だけで置換すると
作用のグラフをスキーム上で扱えないので、相対直積への射を相異性の開部分に持ち上げる。
その際、二座標が作る対角の逆像を比較する。命題D.9 の有限 étale 性はこの開閉部分を
定めるために使い、組の長さと根の総数の一致は必要としない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)

/-- 命題D.9 の `collision` の判定。試験射の二座標がそれぞれ等しければ、
相対直積への射の一意性により、対応する添字対の一致集合の逆像も等しい。 -/
private theorem collision_iff_of_coordinates {f g : T ⟶ power q n}
    {i j k l : Fin n} (hi : f ≫ coordinate q n i = g ≫ coordinate q n k)
    (hj : f ≫ coordinate q n j = g ≫ coordinate q n l) (z : T) :
    f z ∈ collision q n i j ↔ g z ∈ collision q n k l := by
  let pair (a b : Fin n) := pullback.lift (coordinate q n a) (coordinate q n b)
    ((coordinate_projection q n a).trans (coordinate_projection q n b).symm)
  have e : f ≫ pair i j = g ≫ pair k l := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, pair, pullback.lift_fst] using hi
    · simpa only [Category.assoc, pair, pullback.lift_snd] using hj
  change (f ≫ pair i j) z ∈ Set.range (pullback.diagonal q) ↔
    (g ≫ pair k l) z ∈ Set.range (pullback.diagonal q)
  rw [e]

variable [IsFinite q] [Etale q] (σ : Equiv.Perm (Fin n))

/-- 命題D.9 の有限 étale 射の相異なる組を並べ替えても、置換の単射性から
異なる番号に同じ根は現れない。これは `rename` の持ち上げ条件を与える。 -/
private theorem range_rename :
    Set.range (lift q n (forget q n) (fun i => entry q n (σ i))
      (fun i => entry_comp q n (σ i))) ⊆ Set.range (locus q n).ι := by
  rw [range_locus]
  rintro _ ⟨z, rfl⟩
  have hz : (locus q n).ι z ∈ distinct q n := by rw [← range_locus]; exact ⟨z, rfl⟩
  rw [mem_distinct] at hz ⊢
  intro i j h
  apply σ.injective
  apply hz
  have hc := lift_coordinate q n (forget q n) (fun k => entry q n (σ k))
    (fun k => entry_comp q n (σ k))
  exact (collision_iff_of_coordinates q n (g := (locus q n).ι)
    (k := σ i) (l := σ j) (hc i) (hc j) z).mp h

/-- 命題D.9 の有限 étale 射の相異なる組に対する番号の置換。 -/
def rename : tuples q n ⟶ tuples q n :=
  IsOpenImmersion.lift (locus q n).ι _ (range_rename q n σ)

/-- 命題D.9 の `rename` は有限 étale 射の各根の共通の基底を保つ。 -/
theorem rename_forget : rename q n σ ≫ forget q n = forget q n := by
  change rename q n σ ≫ (locus q n).ι ≫ projection q n = forget q n
  rw [rename, ← Category.assoc, IsOpenImmersion.lift_fac, lift_projection]

/-- 命題D.9 の有限 étale 射の番号付けの遷移を与える `rename` の座標公式。 -/
theorem rename_entry (i : Fin n) : rename q n σ ≫ entry q n i = entry q n (σ i) := by
  rw [rename, entry, ← Category.assoc, IsOpenImmersion.lift_fac, lift_coordinate]

/-- 命題D.9 の有限 étale 射の組に対する右作用の積の法則。 -/
theorem rename_mul (τ : Equiv.Perm (Fin n)) :
    rename q n (σ * τ) = rename q n σ ≫ rename q n τ := by
  apply tuple_ext q n
  · rw [rename_forget, Category.assoc, rename_forget, rename_forget]
  · intro i
    rw [rename_entry, Category.assoc, rename_entry, rename_entry, Equiv.Perm.mul_apply]

/-- 命題D.9 の有限 étale 射の組に対する右作用の単位元の法則。空の組を含む。 -/
theorem rename_one : rename q n 1 = 𝟙 (tuples q n) := by
  apply tuple_ext q n
  · rw [rename_forget, Category.id_comp]
  · intro i
    rw [rename_entry, Category.id_comp, Equiv.Perm.one_apply]

/-- 命題D.9 の有限 étale 射の組の自己同型。順射と逆射の射影は
それぞれ置換とその逆置換による `rename` に簡約する。 -/
@[simps]
def renameIso : tuples q n ≅ tuples q n where
  hom := rename q n σ
  inv := rename q n σ⁻¹
  hom_inv_id := by rw [← rename_mul, mul_inv_cancel, rename_one]
  inv_hom_id := by rw [← rename_mul, inv_mul_cancel, rename_one]

end SHIGURE.Diagnostic.Numbering
