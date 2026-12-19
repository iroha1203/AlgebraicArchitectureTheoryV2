import Formal.SHIGURE.Part5.Diagnostics.DivideNames
import Formal.SHIGURE.Part5.Diagnostics.DivideOldSupport

/-!
# 定理16.22　復元した系の再分割同型

## Implementation notes

復元辺の全出現を元の追加辺に戻す全単射を使う。位置が同じかどうかで中心面の三辺の名前を読むため、各面での出現数を制限する必要がない。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Division
open scoped Classical
variable {O : Type w}

namespace Pattern
variable (p : Pattern W O)

/-- 定理16.22 の再分割で中心面の各位置が元の名前に戻る。 -/
theorem link_names (g : p.Central) (i : Fin 3) :
    p.edgeNames (some (some (link (K := p.old) none g i))) = side L g.val i := by
  by_cases h : side p.old g i = none
  · rw [link_of_eq _ _ _ h,p.edgeNames_d]
    exact p.occurrences_symm ⟨(g,i),h⟩
  · rw [link_of_ne _ _ _ h]
    have hn : side L g.val i ∉ Set.range p.d := by
      intro he
      exact h ((p.old_side g i).trans (p.replace_of_mem g i he))
    have e : (⟨side p.old g i,h⟩ : {x : p.old.E // x ≠ none}) =
        ⟨some ⟨side L g.val i,(p.other g i).1,(p.other g i).2,hn⟩,Option.some_ne_none _⟩ :=
      Subtype.ext ((p.old_side g i).trans (p.replace_of_notMem g i hn))
    rw [e,p.edgeNames_kept]

/-- 定理16.22 の再分割同型。頂点の名前は分割点だけを戻し、辺と面は全出現を使う。 -/
def rename : Rename (support none p.oldSupport) W where
  v := Equiv.optionSubtypeNe (L.t p.c)
  e := p.edgeNames
  f := p.faceNames
  src a := by
    change Option (Option (Link (K := p.old) none)) at a
    rcases a with _ | (_ | (⟨_ | a,h⟩ | o))
    · rfl
    · exact p.join
    · exact (h rfl).elim
    · rfl
    · exact (p.ends (p.occurrences.symm o)).1.symm
  tgt a := by
    change Option (Option (Link (K := p.old) none)) at a
    rcases a with _ | (_ | (⟨_ | a,h⟩ | o))
    · rfl
    · rfl
    · exact (h rfl).elim
    · rfl
    · exact (p.ends (p.occurrences.symm o)).2.symm
  first
    | .inl g => p.link_names g 0
    | .inr o => (p.first (p.occurrences.symm o)).symm
  middle
    | .inl g => p.link_names g 1
    | .inr o => (p.middle (p.occurrences.symm o)).symm
  last
    | .inl g => p.link_names g 2
    | .inr o => (p.last (p.occurrences.symm o)).symm
  vertex
    | none => p.sv.symm
    | some _ => rfl
  edge a := by
    change Option (Option (Link (K := p.old) none)) at a
    rcases a with _ | (_ | (⟨_ | a,h⟩ | o))
    · exact p.sc.symm
    · rfl
    · exact (h rfl).elim
    · rfl
    · exact (p.sd (p.occurrences.symm o)).symm
  face
    | .inl _ => rfl
    | .inr o => (p.st (p.occurrences.symm o)).symm

/-- 定理16.22 の再分割同型の辺と面は元の出現名への全単射。 -/
theorem rename_eq :
    p.rename.v none = L.t p.c ∧ p.rename.e = p.edgeNames ∧ p.rename.f = p.faceNames :=
  ⟨rfl,rfl,rfl⟩

end Pattern
end Division

end SHIGURE.Diagnostic.Deformation
