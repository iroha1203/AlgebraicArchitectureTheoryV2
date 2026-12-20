import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Values
import Formal.SHIGURE.Part5.Diagnostics.GlueUnit

/-!
# 例20.15　和集合から全支持への複体同型

## Implementation notes

両領域の和集合が全体であることを支持の外延性に使う。この支持の一致から得る
複体同型は同じ名前の辺の値を保存する。唯一のラベルを外して定理20.14 の
全支持のグラフへ移るときも、代表の値の保存が追跡できる。
-/

namespace SHIGURE.LawSupport

open CategoryTheory Diagnostic Diagnostic.Gluing
universe u v r
noncomputable section

/-- 全支持の領域選択はもとの支持とラベル条件を保つ。 -/
theorem whole_area {K : Cells.{u}} {T : Type v} (P : Area K T Unit)
    (A : Set T) (h : A = Set.univ) : P.part A = P := by
  have e : P.support.restrict A = P.support := by
    subst A
    apply Support.ext <;> intro x <;> exact Set.inter_univ _
  cases P
  unfold Area.part
  dsimp only at e ⊢
  congr

/-- 例20.15 の和集合で支持の一致を複体に移す同型。 -/
def sameIso {K : Cells.{u}} {T : Type v} (P Q : Area K T Unit)
    (Λ : Type r) [Field Λ] (h : P = Q) : P.complex Λ ≅ Q.complex Λ :=
  eqToIso (congrArg (fun R : Area K T Unit => R.complex Λ) h)

/-- 例20.15 で同じ支持の複体へ移るときに、辺ごとの値が保たれる。 -/
theorem sameIso_edge {K : Cells.{u}} {T : Type v} (P Q : Area K T Unit)
    (Λ : Type r) [Field Λ] (h : P = Q) (z : Family.C1 P.cells Λ)
    (x : (P.cells ()).E) (y : (Q.cells ()).E) (e : x.val = y.val) :
    (sameIso P Q Λ h).hom.f 1 z () y = z () x := by
  subst Q
  exact congrArg (z ()) (Subtype.ext e.symm)

namespace Cycle
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の細かい和集合が定理20.14 の全支持となること。 -/
theorem union_eq : unionArea k = fineArea k :=
  whole_area (fineArea k) _ (fiber_covers k)

/-- 例20.15 の細かい和集合から定理20.14 の全支持のグラフへの同型。 -/
def unionIso : (unionArea k).complex Λ ≅ (full k).cochains Λ :=
  sameIso (unionArea k) (fineArea k) Λ (union_eq k) ≪≫ (fineArea k).unitIso Λ

/-- 例20.15 の代表の値は同型の下で定理20.14 の a₀ の一点支持の値に一致。 -/
theorem unionIso_edge :
    (unionIso k Λ).hom.f 1 (unionPulse k Λ) = pulse k Λ 1 := by
  funext f
  obtain ⟨s, hs, _⟩ := f.property
  have hm : s ∈ leftFiber k ∪ rightFiber k := by rw [fiber_covers]; exact Set.mem_univ _
  let e : ((unionArea k).cells ()).E := ⟨f.val, s, ⟨hs, hm⟩, Set.mem_univ _⟩
  exact (sameIso_edge (unionArea k) (fineArea k) Λ (union_eq k)
    (unionPulse k Λ) e f rfl).trans (unionPulse_value k Λ e f rfl)

end Cycle
end
end SHIGURE.LawSupport
