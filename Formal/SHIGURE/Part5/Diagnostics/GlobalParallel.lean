import Formal.SHIGURE.Part5.Diagnostics.GlobalActualTest

/-!
# 定理16.25　平行な二辺を一本に写す実セル比較

## Implementation notes

細側では二辺の出現を区別し、各辺が別の一点で見えるようにする。
両端点は両方の点で見えるので、頂点から交差生成した支持では二辺を区別できない。
そこで定義16.1 の一般支持を使う。粗側の一本はどちらの点でも見える。
命題16.2 の比較は頂点と支持点を固定し、各辺を同じ非退化辺に送る。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Gluing.ParallelExample

/-- 定義16.1 の実例で使う二頂点のセル系。辺の出現の有限性だけを引数とする。 -/
def graph (E : Type) [Finite E] : Cells where
  V := Bool
  E := E
  F := Empty
  s _ := false
  t _ := true
  e01 := Empty.elim
  e02 := Empty.elim
  e12 := Empty.elim
  v0 := Empty.elim
  v1 := Empty.elim
  v2 := Empty.elim

/-- 定理16.25 の例の共通データ。定義16.1 の支持包含は両頂点の全支持から従う。 -/
private def region {E : Type} [Finite E] (S : E → Set Bool) : Area (graph E) Bool Unit where
  support := ⟨fun _ => Set.univ, S, Empty.elim⟩
  mono := {
    src := fun _ => Set.subset_univ _
    tgt := fun _ => Set.subset_univ _
    first := fun x => Empty.elim x
    middle := fun x => Empty.elim x
    last := fun x => Empty.elim x }
  values _ := Set.univ

/-- 定理16.25 の細側。各点ではその点を添字に持つ一本だけが見える。 -/
def fine : Area (graph Bool) Bool Unit := region (fun b => {b})

/-- 定理16.25 の粗側。唯一の辺の支持は両領域を含む。 -/
def coarse : Area (graph Unit) Bool Unit := region (fun _ => Set.univ)

/-- 命題16.2 の比較データ。頂点はそのままにして平行辺を同じ辺に送る。 -/
def fold : CellMap (graph Bool) (graph Unit) :=
  ⟨id, fun _ => some (), Empty.elim⟩

/-- 命題16.2 の整合条件は端点の一致と面の不在から従う。 -/
theorem fold_compatible : fold.Compatible where
  edge _ _ _ := ⟨rfl, rfl⟩
  collapse _ h := by cases h
  face := fun x => Empty.elim x
  cancel := fun x => Empty.elim x

/-- 命題16.2 の支持保存。粗側が全支持なので両方の辺に適用できる。 -/
theorem fold_maps : fold.MapsSupport id fine.support coarse.support where
  vertex _ _ _ := Set.mem_univ _
  edge _ _ _ _ _ := Set.mem_univ _
  face := fun x => Empty.elim x

/-- 定理16.25 の単一ラベルの値保存。両側の値集合は全体である。 -/
theorem fold_values : ∀ l, Set.MapsTo id (fine.values l) (coarse.values l) :=
  fun _ _ h => h

/-- 定理16.25 の局所計算用。細側の一点領域での可視性から辺を特定する。 -/
theorem fine_local_edge (b : Bool) (e : ((fine.part {b}).cells ()).E) : e.val = b := by
  obtain ⟨t, ⟨he, hb⟩, _⟩ := e.property
  exact (show t = e.val from he).symm.trans hb

/-- 定理16.25 の大域計算用。和集合では細側の両方の辺が見える。 -/
def fine_union_edge (b : Bool) : ((fine.part ({false} ∪ {true})).cells ()).E :=
  ⟨b, b, ⟨rfl, by cases b <;> simp⟩, Set.mem_univ _⟩

/-- 定理16.25 の粗側の計算用。領域の一点が唯一の辺の可視性を与える。 -/
def coarse_edge (A : Set Bool) (h : A.Nonempty) : ((coarse.part A).cells ()).E :=
  ⟨(), h.choose, ⟨Set.mem_univ _, h.choose_spec⟩, Set.mem_univ _⟩

end SHIGURE.Diagnostic.Gluing.ParallelExample
