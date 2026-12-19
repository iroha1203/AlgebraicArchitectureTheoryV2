import Formal.SHIGURE.Part4.Ariadne.ScopeNative
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionDegrees

/-!
# 構成16.28　許可範囲の整数複体

## Implementation notes

第11章の複体の負次数を第13章の regrade で零に延長し、付録 C の整数次数にそろえる。微分を行列から作り直すと原始操作の比較との同一性が失われるので、同じ複体から座標を取り出す。
-/

open CategoryTheory Module
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
open SHIGURE.Exhaustion
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (L : Layout K) (H : Frame K R) (S : Set L.Candidate)

/-- 構成16.28 の許可範囲 S に対する整数複体。 -/
abbrev complex := regrade.obj (L.scopedComplex H S)

/-- 構成16.28 の零次の項は許可範囲を保つ再同定の群。 -/
def vertices : (complex L H S).X 0 ≃+ L.C0 R S :=
  (nonnegative (L.scopedComplex H S) (a := 0) (b := 0) rfl).toLinearEquiv.toAddEquiv.trans
    AddEquiv.ulift

/-- 構成16.28 の一次の項は許可補正の群。 -/
def edges : (complex L H S).X 1 ≃+ L.C1 R S :=
  (nonnegative (L.scopedComplex H S) (a := 1) (b := 1) rfl).toLinearEquiv.toAddEquiv.trans
    AddEquiv.ulift

/-- 構成16.28 の二次の項は固定面で消える面座標の群。 -/
def faces : (complex L H S).X 2 ≃+ L.C2 R :=
  (nonnegative (L.scopedComplex H S) (a := 2) (b := 2) rfl).toLinearEquiv.toAddEquiv.trans
    AddEquiv.ulift

/-- 構成16.28 の三次の項は固定 3 セルで消える座標の群。 -/
def triples : (complex L H S).X 3 ≃+ L.C3 R :=
  (nonnegative (L.scopedComplex H S) (a := 3) (b := 3) rfl).toLinearEquiv.toAddEquiv.trans
    AddEquiv.ulift

/-- 構成16.28 の整数複体は 0 から 3 の範囲に台を持つ。 -/
theorem outside (k : ℤ) (hk : k < 0 ∨ 3 < k) : Subsingleton ((complex L H S).X k) := by
  rcases hk with h | h
  · exact absent _ _ ((ComplexShape.notMem_range_embeddingUpIntGE_iff _ _).mpr h)
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = ((a + 4 : ℕ) : ℤ) := ⟨(k-4).toNat, by omega⟩
  haveI : Subsingleton ((L.scopedComplex H S).X (a+4)) :=
    inferInstanceAs (Subsingleton PUnit.{max u v s r t + 1})
  exact (nonnegative (L.scopedComplex H S) (a := a+4) (b := ((a+4 : ℕ) : ℤ))
    (by simp)).toLinearEquiv.injective.subsingleton

end SHIGURE.Ariadne.Integral
