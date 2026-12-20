import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Naturality

/-!
# 例20.10　単一の有向辺の対照例

## Implementation notes

頂点二つを `Bool`、辺を false から true への一本とする。可視辺があるときは
その値を終点に置いて原始関数を与える。商の H¹ だけを調べる方法では、
併合前の H¹ が消えることと比較の全射性が残る。
-/

namespace SHIGURE.Coarsening.Interval

open Diagnostic

/-- 例20.10 の二頂点一辺の表。全頂点を唯一の値が支持する。 -/
abbrev segment : Table where
  S := Unit
  T := Unit
  V := Bool
  read := id
  surj := Function.surjective_id
  edge x y := x = false ∧ y = true
  edgeDec := fun _ _ => by infer_instance
  noLoop := by decide
  support _ _ := True
  supportDec := fun _ _ => isTrue trivial
  supported _ := ⟨(), trivial⟩

/-- 例20.10 の併合前には唯一の有向辺がある。 -/
theorem unique_edge : Nonempty segment.Edge ∧ Subsingleton segment.Edge := by
  refine ⟨⟨⟨(false, true), rfl, rfl⟩⟩, ⟨fun x y => ?_⟩⟩
  exact Subtype.ext (Prod.ext (x.property.1.trans y.property.1.symm)
    (x.property.2.trans y.property.2.symm))

/-- 例20.10 の辺関数はすべて端点差。頂点関数を全可視範囲で構成する。 -/
theorem exact_cochain (A : Set segment.T) (z : (segment.graph A).E → ℚ) :
    ∃ x, (segment.graph A).d0 ℚ x = z := by
  by_cases h : Nonempty (segment.graph A).E
  · obtain ⟨e⟩ := h
    let value (b : Bool) := if b then z e else 0
    refine ⟨fun v => value v.val, ?_⟩
    funext d
    have ed : d = e := Subtype.ext (unique_edge.2.elim d.val e.val)
    subst d
    rw [Cells.d0_apply]
    change value e.val.val.2 - value e.val.val.1 = z e
    rw [e.val.property.1, e.val.property.2]
    exact sub_zero _
  · exact ⟨0, funext fun e => (h ⟨e⟩).elim⟩

/-- 例20.10 の一辺のグラフの H¹ は併合前に零。 -/
theorem fine_zero (A : Set segment.T) : Subsingleton (segment.H1 A) := by
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := classOf_surjective _ a
  obtain ⟨y, rfl⟩ := classOf_surjective _ b
  exact (classOf_eq x y).mpr (exact_cochain A _)

/-- 例20.10 の全併合は併合前後で H¹ が零であり安全。 -/
theorem top_safe : segment.Safe ⊤ := by
  intro A
  haveI := segment.h1_top A
  haveI := fine_zero ((⊤ : Partition segment.T).proj ⁻¹' A)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- 例20.10 の全併合だけが極大安全元になる。 -/
theorem maximal_iff (R : segment.Candidate) : Maximal segment.Safe R ↔ R = ⊤ :=
  ⟨fun h => le_antisymm le_top (h.2 top_safe le_top),
    by rintro rfl; exact ⟨top_safe, fun _ _ _ => le_top⟩⟩

/-- 例20.10 の唯一の極大安全元は全自己同型で固定される。 -/
theorem top_fixed : segment.Fixed ⊤ :=
  fun a => (maximal_iff _).mp (a.maximal_transport _ ((maximal_iff _).mpr rfl))

/-- 例20.10 の対照例では自然な選択が存在する。 -/
theorem choosable : segment.Choosable :=
  segment.choosable_iff.mpr ⟨⊤, (maximal_iff _).mpr rfl, top_fixed⟩

end SHIGURE.Coarsening.Interval
