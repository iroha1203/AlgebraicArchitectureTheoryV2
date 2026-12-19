import Formal.SHIGURE.Part5.Diagnostics.CopyBase
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 例16.23　全支持の一面三角形のコホモロジー

## Implementation notes

§16.8 の順序 01、02、12 で辺に番号を付ける。構成16.2a の面なし三角形は
最後の辺が 20 の向きなので、ここでは定義16.1 の三辺の交代和を直接使う。
全支持は一点集合上で実現し、各セルが選ばれることを可視部分系で確かめる。
体上の次元計算では一般の可換環を扱えないため、両次数で代表の原始元を構成する。
-/

universe r

noncomputable section
namespace SHIGURE.Diagnostic.Duplicate

/-- 例16.23 の複製前の三角形。三頂点、三辺、一面を有限型で指定する。 -/
def triangle : Cells.{0} where
  V := Fin 3
  E := Fin 3
  F := Unit
  s i := if i = 2 then 1 else 0
  t i := if i = 0 then 1 else 2
  e01 _ := 0
  e02 _ := 1
  e12 _ := 2
  v0 _ := rfl
  v1 _ := rfl
  v2 _ := rfl

/-- 例16.23 の全支持。全てのセルに唯一の点を与える。 -/
def triangleSupport : Support triangle Unit where
  v _ := Set.univ
  e _ := Set.univ
  f _ := Set.univ

/-- 例16.23 の支持は全て等しいため、定義16.1 の face 単調性を満たす。 -/
theorem triangle_mono : triangleSupport.FaceMono :=
  ⟨fun _ => Set.Subset.rfl, fun _ => Set.Subset.rfl, fun _ => Set.Subset.rfl,
    fun _ => Set.Subset.rfl, fun _ => Set.Subset.rfl⟩

/-- 例16.23 の全支持を各次数で確認する。 -/
theorem triangle_full :
    (∀ v, triangleSupport.v v = Set.univ) ∧ (∀ e, triangleSupport.e e = Set.univ) ∧
      (∀ f, triangleSupport.f f = Set.univ) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- 例16.23 の一点を選ぶと、定義16.1 の可視部分系に各セルが一度ずつ現れる。 -/
theorem triangle_visible :
    let K := triangleSupport.visible triangle_mono Set.univ
    (∀ v : triangle.V, ∃! w : K.V, w.val = v) ∧
      (∀ e : triangle.E, ∃! a : K.E, a.val = e) ∧
      (∀ f : triangle.F, ∃! b : K.F, b.val = f) := by
  intro K
  refine ⟨?_, ?_, ?_⟩ <;> intro x <;>
    exact ⟨⟨x, (), Set.mem_univ _, Set.mem_univ _⟩, rfl, fun _ h => Subtype.ext h⟩

variable (Λ : Type r) [CommRing Λ]

/-- 例16.23 の一次の計算。定義16.1 の閉条件により、頂点 0 からの二辺の値で
定めた頂点関数が三本目でも指定の差を持つ。 -/
private theorem triangle_exact (z : Fin 3 → Λ) (hz : triangle.d1 Λ z = 0) :
    z ∈ LinearMap.range (triangle.d0 Λ) := by
  have h := congrFun hz ()
  rw [Cells.d1_apply] at h
  change z 0 - z 1 + z 2 = 0 at h
  let a : Fin 3 → Λ := fun i => if i = 0 then 0 else if i = 1 then z 0 else z 1
  refine ⟨a, ?_⟩
  funext i
  rw [Cells.d0_apply]
  change Fin 3 at i
  match i with
  | 0 => exact sub_zero (z 0)
  | 1 => exact sub_zero (z 1)
  | 2 => exact (neg_sub (z 0) (z 1)).symm.trans (neg_eq_of_add_eq_zero_right h)

/-- 例16.23 の複製前の一次消滅。§16.8 の任意の可換係数環で各類の代表を使う。 -/
theorem triangle_one (x : (triangle.cochains Λ).homology 1) : x = 0 := by
  obtain ⟨z, rfl⟩ := classOf_surjective (triangle.cochains Λ) 1 x
  rw [classOf_eq_zero_iff]
  change z.val ∈ LinearMap.range ((triangle.cochains Λ).d 0 1).hom
  rw [Cells.cochains_d_zero]
  apply triangle_exact Λ
  have hz : (triangle.cochains Λ).d 1 2 z.val = 0 := z.property
  rw [Cells.cochains_d_one] at hz
  exact hz

/-- 例16.23 の複製前の二次消滅。§16.8 の任意の可換係数環で、
唯一の面の値を辺 01 に置くと各類の代表の原始元になる。 -/
theorem triangle_two (x : (triangle.cochains Λ).homology 2) : x = 0 := by
  obtain ⟨z, rfl⟩ := classOf_surjective (triangle.cochains Λ) 2 x
  rw [classOf_eq_zero_iff]
  change z.val ∈ LinearMap.range ((triangle.cochains Λ).d 1 2).hom
  rw [Cells.cochains_d_one]
  let y : Unit → Λ := z.val
  let a : Fin 3 → Λ := fun i => if i = 0 then y () else 0
  refine ⟨a, ?_⟩
  change triangle.d1 Λ a = y
  funext f
  rw [Cells.d1_apply]
  change y () - 0 + 0 = y ()
  rw [sub_zero, add_zero]

end SHIGURE.Diagnostic.Duplicate
