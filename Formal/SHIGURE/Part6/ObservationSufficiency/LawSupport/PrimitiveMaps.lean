import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Path
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Empty
import Formal.SHIGURE.Part5.Diagnostics.CellMapSupport

/-!
# 定理20.14　原始セル対応と粗い側の消滅

## Implementation notes

一頂点への写像と全辺の退化を指定し、支持包含を原始頂点支持から導出する。
両比較の粗い側は同じ可視複体なので、空の範囲も含めて一次の消滅を一度示せばよい。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
universe r
variable (k : ℕ) (closed : Bool)

/-- 定理20.14 の全細頂点を一点へ、全細辺を退化記号へ送る対応。 -/
def collapse : CellMap (cells k closed) point where
  v _ := ()
  e _ := none
  f _ := none

/-- 定理20.14 の退化辺では端点像が一致する。面は無い。 -/
theorem compatible : (collapse k closed).Compatible where
  edge _ _ h := by cases h
  collapse _ _ := rfl
  face f := nomatch f
  cancel f := nomatch f

/-- 粗頂点が全支持を持つため命題16.2 の支持条件が成立する。 -/
theorem maps :
    (collapse k closed).MapsSupport (read k) (fineSupport k closed) (coarseSupport k) :=
  (compatible k closed).maps_generated (Support.generated_mono (K := cells k closed) tags)
    (fun _ => Set.univ)
    (fun _ _ _ => Set.mem_univ _)

/-- 定理20.14 の原始比較。偽で道、真で閉路になる。 -/
def system : Primitive (Source k) (Source k) (C k) (cells k closed) point where
  fine := id
  coarse := read k
  fine_surj := Function.surjective_id
  coarse_surj := read_surj k
  ρ := read k
  factor := rfl
  left := fineSupport k closed
  right := coarseSupport k
  left_mono := Support.generated_mono (K := cells k closed) tags
  right_mono := Support.generated_mono (K := point) (fun _ => Set.univ)
  cells := collapse k closed
  compatible := compatible k closed
  maps := maps k closed

variable {k}

/-- 定理20.14 の二つの比較で Source、reading および頂点支持は共通。 -/
theorem same_data (k : ℕ) :
    (system k true).fine = (system k false).fine ∧
      (system k true).coarse = (system k false).coarse ∧
      (system k true).left.v = (system k false).left.v ∧
      (system k true).right = (system k false).right :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 定理20.14 の細かい側の可視グラフ。 -/
abbrev fine (A : Set (C k)) := (system k closed).fineCells (read k ⁻¹' A)

/-- 定理20.14 の粗い側の可視グラフ。 -/
abbrev coarse (A : Set (C k)) := (coarseSupport k).visible
  (Support.generated_mono (K := point) (fun _ => Set.univ)) A

/-- 全ての支持範囲で粗い側の H¹ は零。 -/
theorem coarse_zero (A : Set (C k)) (Λ : Type r) [Field Λ] :
    Subsingleton (((coarse A).cochains Λ).homology 1) :=
  h1_no_edges Λ _ ⟨fun e => Empty.elim e.val⟩

end SHIGURE.LawSupport.Cycle
