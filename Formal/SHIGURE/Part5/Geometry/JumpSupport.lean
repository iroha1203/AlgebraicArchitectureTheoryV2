import Formal.SHIGURE.Part5.Diagnostics.Triangle
import Formal.SHIGURE.Part5.Diagnostics.GlueComparison
import Formal.SHIGURE.Part5.Geometry.ScalarInput

/-!
# 例16.11　三角形の各辺に置いた Source と全辺の可視性

## Implementation notes

構成16.2a の面のない三角形の各辺に、補助添字で区別する Source を置く。
頂点支持は両端で定める。二つの読み出しの交差でも同じ周期計算を使えるよう、
全辺の可視性は定理16.24 の領域系で定義する。
-/

open CategoryTheory
open SHIGURE.Diagnostic.Gluing
noncomputable section
universe u v r
namespace SHIGURE.Diagnostic.Jump

/-- 例16.11 の各辺に添字型 J だけ Source を置き、その両端を支持する。 -/
def support (J : Type) : Support Triangle.cells (Fin 3 × J) where
  v v := {s | s.1 = v ∨ s.1 + 1 = v}
  e e := {s | s.1 = e}
  f _ := ∅

/-- 例16.11 の辺で読める Source はちょうどその辺に置かれたもの。 -/
theorem mem_edge {J : Type} (s : Fin 3 × J) (i : Fin 3) :
    s ∈ (support J).e i ↔ s.1 = i := Iff.rfl

/-- 例16.11 の頂点では、その頂点を端点とする辺の Source をすべて読む。 -/
theorem mem_vertex {J : Type} (s : Fin 3 × J) (i : Fin 3) :
    s ∈ (support J).v i ↔ s.1 = i ∨ s.1 + 1 = i := Iff.rfl

/-- 例16.11 の両端での支持から構成16.8 の面単調性を得る。 -/
theorem mono (J : Type) : (support J).FaceMono where
  src _ _ h := Or.inl h
  tgt _ _ h := Or.inr (congrArg (fun i : Fin 3 => i + 1) h)
  first f := Empty.elim f
  middle f := Empty.elim f
  last f := Empty.elim f

variable {T : Type u} {I : Type v} (P : Area Triangle.cells T I)

/-- 例16.11 の値ブロックが一周する条件。各辺で選ぶ Source は異なってよい。 -/
def Full (i : I) : Prop := ∀ j : Fin 3, ∃ t ∈ P.support.e j, t ∈ P.values i

/-- 例16.11 の閉路が見えるとき、各辺を値ブロックの辺として取る。 -/
def edge {i : I} (h : Full P i) (j : Fin 3) : (P.cells i).E := ⟨j, h j⟩

/-- 例16.11 の閉路の指定された辺は同じ辺番号を保つ。 -/
theorem edge_val {i : I} (h : Full P i) (j : Fin 3) : (edge P h j).val = j := rfl

end SHIGURE.Diagnostic.Jump
