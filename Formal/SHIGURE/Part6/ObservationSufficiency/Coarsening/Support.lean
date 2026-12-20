import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.H1

/-!
# 構成20.8　支持の交差を商で再計算する例

## Implementation notes

二つの頂点を異なる値だけで支持する。値の同一視で初めて可視となる二本の
有向辺を具体的に作り、比較の核が消えないことを示す。元の辺支持の像を使う
方法との違いと、安全性の単調性を使わずに候補を調べる理由が同時に分かる。
-/

namespace SHIGURE.Coarsening.Separated

open Diagnostic

/-- 構成20.8 の二頂点、二方向の辺、互いに素な頂点支持の例。 -/
abbrev table : Table where
  S := Bool
  T := Bool
  V := Bool
  read := id
  surj := Function.surjective_id
  edge v w := v ≠ w
  edgeDec := fun _ _ => by infer_instance
  noLoop _ := fun h => h rfl
  support v t := v = t
  supportDec := fun _ _ => by infer_instance
  supported v := ⟨v, rfl⟩

/-- 各頂点は全範囲で可視、それぞれの値でだけ支持される。 -/
theorem vertices (v : table.V) :
    (∃ x : (table.graph Set.univ).V, x.val = v) ∧ ¬ table.support v (!v) :=
  ⟨(table.vertex_iff _ _).mpr ⟨v, rfl, Set.mem_univ _⟩, by cases v <;> decide⟩

/-- 構成20.8 の細辺の支持には、頂点を同時に支持する値がない。 -/
theorem disjoint {v w : table.V} (h : v ≠ w) (t : table.T) :
    t ∉ table.edgeSupport v w := fun k => h (k.1.trans k.2.symm)

/-- どの範囲でも可視辺がないので細い側の H¹ は零。 -/
theorem fine_zero (A : Set table.T) : Subsingleton (table.H1 A) := by
  apply table.h1_zero_of_no_edges
  refine ⟨fun e => ?_⟩
  obtain ⟨t, ht, _⟩ := e.property
  exact disjoint e.val.property t ht

/-- 構成20.8 で値だけを同一視する候補。 -/
abbrev merge : table.Candidate := (⊤, ⊥)

/-- 商では二頂点の支持が共通の値を含む。 -/
theorem common (v w : table.V) :
    merge.1.proj false ∈ (table.quotient merge).edgeSupport (merge.2.proj v) (merge.2.proj w) :=
  ⟨⟨v, v, rfl, rfl, Partition.top_proj _ _⟩, ⟨w, w, rfl, rfl, Partition.top_proj _ _⟩⟩

/-- 値の併合後の可視グラフ。 -/
abbrev pair := (table.quotient merge).graph Set.univ

/-- 逆向きの二辺はいずれも同一視後の商支持によって可視となる。 -/
def arrow (v w : table.V) (h : v ≠ w) : pair.E :=
  ⟨⟨(merge.2.proj v, merge.2.proj w), fun he => h (Partition.bot_injective he),
    v, w, h, rfl, rfl⟩, _, common v w, Set.mem_univ _⟩

/-- 併合後の可視辺に定数 1 を載せると、二方向の端点差が相殺するため完全にならない。 -/
theorem one_ne_zero : classOf pair (fun _ => 1) ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := (classOf_zero _).mp h
  let e := arrow false true (by decide)
  have h₁ := congrFun hx e
  have h₂ := congrFun hx (arrow true false (by decide))
  rw [Cells.d0_apply] at h₁ h₂
  change x (pair.s e) - x (pair.t e) = 1 at h₂
  rw [← neg_sub, h₁] at h₂
  exact (by decide : -(1 : ℚ) ≠ 1) h₂

/-- 商の非零類が細い側で零になり、値だけを同一視する候補は安全性に反する。 -/
theorem not_safe : ¬ table.Safe merge := by
  intro h
  haveI := fine_zero (merge.1.proj ⁻¹' Set.univ)
  exact one_ne_zero ((h Set.univ).1 (Subsingleton.elim _ _))

/-- 頂点も併せて同一視すれば両側の H¹ が零となり安全。 -/
theorem top_safe : table.Safe ⊤ := by
  intro A
  haveI := table.h1_top A
  haveI := fine_zero ((⊤ : Partition table.T).proj ⁻¹' A)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

end SHIGURE.Coarsening.Separated
