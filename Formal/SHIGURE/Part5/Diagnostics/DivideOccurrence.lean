import Formal.SHIGURE.Part5.Diagnostics.DivideRecover

/-!
# 定理16.22　復元した辺の全出現

## Implementation notes

追加面を除いた各位置で、再展開の対象が一つの指定出現に限られることを全接続の同値から読む。出現数の一致だけでは各追加面の名前を復元できないので、位置を保つ全単射を作る。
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

/-- 定理16.22 の復元で追加面から分離された中心面。 -/
def central (o : O) : p.Central :=
  ⟨p.center o,by rintro ⟨q,h⟩; exact p.separate o q h.symm⟩

/-- 定理16.22 の指定出現は復元された辺の出現を与える。 -/
def occurrence (o : O) : Occ (K := p.old) none :=
  ⟨(p.central o,p.pos o),by
    rw [p.old_side]
    exact p.replace_of_mem _ _ ⟨o,(p.center_side o).symm⟩⟩

/-- 定理16.22 の復元した出現の明示式。 -/
theorem occurrence_val (o : O) : (p.occurrence o).val = (p.central o,p.pos o) := rfl

/-- 定理16.22 の位置の単射性を用いた出現の相異。 -/
theorem occurrence_injective : Function.Injective p.occurrence := by
  intro o q h
  apply p.center_injective
  exact congrArg (fun a : Occ (K := p.old) none => (a.val.1.val,a.val.2)) h

/-- 定理16.22 の復元された辺の任意の出現は指定出現から来る。 -/
theorem occurrence_surjective : Function.Surjective p.occurrence := by
  rintro ⟨⟨g,i⟩,h⟩
  change side p.old g i = none at h
  rw [p.old_side] at h
  by_cases he : side L g.val i ∈ Set.range p.d
  · obtain ⟨o,ho⟩ := he
    rcases (p.at_d _ _ o).mp ho.symm with ⟨ht,_⟩ | ⟨hg,hi⟩
    · exact (g.property ⟨o,ht.symm⟩).elim
    · exact ⟨o,Subtype.ext (Prod.ext (Subtype.ext hg.symm) hi.symm)⟩
  · rw [p.replace_of_notMem _ _ he] at h
    cases h

/-- 定理16.22 の再展開の出現全単射。空の添字型も含む。 -/
def occurrences : O ≃ Occ (K := p.old) none :=
  Equiv.ofBijective p.occurrence ⟨p.occurrence_injective,p.occurrence_surjective⟩

/-- 定理16.22 の出現全単射の順向きは指定された中心面と位置を取る。 -/
theorem occurrences_apply (o : O) : p.occurrences o = p.occurrence o := rfl

/-- 定理16.22 の出現全単射の逆向きが元の表での辺の名前を復元する。 -/
theorem occurrences_symm (o : Occ (K := p.old) none) :
    p.d (p.occurrences.symm o) = side L o.val.1.val o.val.2 := by
  obtain ⟨q,rfl⟩ := p.occurrences.surjective o
  rw [Equiv.symm_apply_apply]
  exact (p.center_side q).symm

end Pattern
end Division

end SHIGURE.Diagnostic.Deformation
