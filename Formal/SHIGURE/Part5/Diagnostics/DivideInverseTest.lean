import Formal.SHIGURE.Part5.Diagnostics.DivideOccurrence
import Formal.SHIGURE.Part5.Diagnostics.DivideTest
import Formal.SHIGURE.Part5.Diagnostics.DivideForward

/-!
# 定理16.22　逆パターンの空の場合と重複する場合

## Implementation notes

復元した辺の出現全単射を、一面で三度同じ辺を使う表と、面を一つも持たない表で評価する。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Division
open scoped Classical
variable (e : K.E)

open Example

/-- 定理16.22 の検査。辺が一本だけの入力は空の出現添字でも逆パターンにならない。 -/
theorem loop_no_pattern : IsEmpty (Pattern supported Empty) :=
  ⟨fun p => p.cb (Subsingleton.elim (α := Unit) _ _)⟩

/-- 定理16.22 の逆パターンは同じ中心面の異なる位置を復元後も区別する。 -/
theorem recovered_triple (i j : Fin 3) (h : i ≠ j) :
    let p := pattern () supported
    (p.occurrences (triple i)).val.1 = (p.occurrences (triple j)).val.1 ∧
      p.occurrences (triple i) ≠ p.occurrences (triple j) := by
  intro p
  refine ⟨rfl,fun he => h ?_⟩
  exact congrArg (fun a : Occ (K := loop) () => a.val.2) (p.occurrences.injective he)

/-- 定理16.22 の面のないループの全支持。 -/
def bareFull := Support.generated bare (fun _ => (Set.univ : Set Unit))

/-- 定理16.22 の空の出現表から復元した辺はどの面にも接しない。 -/
theorem recovered_bare :
    IsEmpty (Occ (K := (pattern () bareFull).old) none) :=
  ⟨fun o => bare_empty.1.false ((pattern () bareFull).occurrences.symm o)⟩

end Division

end SHIGURE.Diagnostic.Deformation
