import Formal.SHIGURE.Part5.Diagnostics.CellMapVisible
import Mathlib.Data.Fintype.Powerset

/-!
# 20.6 節　面を含む可視制限の列挙

## Implementation notes

定義16.1 のセル系が持つ有限性に対して、計算用の有限表と等号の判定を明示する。
セルの支持には各値の所属検査だけを要求する。可視セルは支持との交わりが
空でないものを一度ずつ列挙し、可視性を示す値ごとに複製しない。
-/

namespace SHIGURE.LawSupport.FaceTest

open Diagnostic
universe u v

/-- 20.6 節の有限セルの列挙と等号検査。 -/
structure Index (K : Cells.{u}) where
  /-- 頂点の有限表。 -/
  [vertices : Fintype K.V]
  /-- 辺の有限表。 -/
  [edges : Fintype K.E]
  /-- 面の有限表。 -/
  [faces : Fintype K.F]
  /-- 頂点の一致判定。 -/
  [vertexEq : DecidableEq K.V]
  /-- 辺の一致判定。 -/
  [edgeEq : DecidableEq K.E]
  /-- 面の一致判定。 -/
  [faceEq : DecidableEq K.F]

variable {K : Cells.{u}} {T : Type v}

/-- 支持を持つ有限表。定義16.1 の各支持集合に対して値の所属を検査できる。 -/
structure Table (σ : Support K T) extends Index K where
  /-- 頂点支持の所属判定。 -/
  hasV (v : K.V) : DecidablePred (· ∈ σ.v v)
  /-- 辺支持の所属判定。 -/
  hasE (e : K.E) : DecidablePred (· ∈ σ.e e)
  /-- 面支持の所属判定。 -/
  hasF (f : K.F) : DecidablePred (· ∈ σ.f f)

variable [Fintype T] {σ : Support K T}

/-- 一つの次元について見えるセルを列挙する。 -/
def enumerate {X : Type u} [Fintype X] (C : X → Set T)
    (has : ∀ x, DecidablePred (· ∈ C x)) (A : Set T) [DecidablePred (· ∈ A)] :
    Fintype {x // ∃ t, t ∈ C x ∧ t ∈ A} :=
  letI : ∀ x t, Decidable (t ∈ C x) := has
  inferInstance

/-- 20.6 節の入力の支持部分集合に対応する可視制限の有限表。 -/
def Table.visible (b : Table σ) (h : σ.FaceMono) (A : Set T) [DecidablePred (· ∈ A)] :
    Index (σ.visible h A) := by
  letI := b.vertexEq
  letI := b.edgeEq
  letI := b.faceEq
  letI := b.vertices
  letI := b.edges
  letI := b.faces
  exact {
    vertices := enumerate σ.v b.hasV A
    edges := enumerate σ.e b.hasE A
    faces := enumerate σ.f b.hasF A
    vertexEq := inferInstanceAs (DecidableEq {x // ∃ t, t ∈ σ.v x ∧ t ∈ A})
    edgeEq := inferInstanceAs (DecidableEq {x // ∃ t, t ∈ σ.e x ∧ t ∈ A})
    faceEq := inferInstanceAs (DecidableEq {x // ∃ t, t ∈ σ.f x ∧ t ∈ A}) }

end SHIGURE.LawSupport.FaceTest
