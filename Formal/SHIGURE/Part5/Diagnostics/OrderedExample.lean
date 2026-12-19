import Formal.SHIGURE.Part5.Diagnostics.OrderedComp
import Formal.SHIGURE.Part5.Diagnostics.CoverCellsExample
import Formal.SHIGURE.Part5.Diagnostics.CellMapDual

/-!
# 構成16.2a　第3章の二被覆の交差

## Implementation notes

二被覆の添字 false < true を用い、二点を保つ場合と逆転させた場合に、同じ昇順辺の扱いを比較する。
-/

noncomputable section
namespace SHIGURE.Diagnostic.CoverExample

open CategoryTheory SHIGURE.Chapter3.OmittedLaw

/-- 構成16.2a で第3章の二被覆に昇順添字を使う。 -/
def ascending : CoverCells primitiveCover := ⟨Ordered.cells Bool, Equiv.refl Bool⟩

/-- 構成16.2a の二重交差の出現。 -/
def bridge : Ordered.Edge Bool := ⟨(false,true), by decide⟩

/-- 構成16.2a の二重交差は定義16.1 の実例と同じ宣言文脈を与える。 -/
theorem bridge_context : ascending.edge bridge = diagram.edge (true,false) := rfl

/-- 構成16.2a の辺を保持する恒等細分。 -/
theorem kept : Ordered.map (id : Bool → Bool) = CellMap.identity (Ordered.cells Bool) :=
  Ordered.map_id Bool

/-- 構成16.2a の順序を逆転させたとき、退化辺の整合性が破れる。 -/
theorem reversed : ¬ (Ordered.map Bool.not).Compatible := by
  intro h
  exact (by decide : true ≠ false) (h.collapse bridge rfl)

/-- 構成16.2a の肯定例を命題16.2 の双対射に渡す。 -/
theorem kept_map (Λ : Type*) [CommRing Λ] :
    ∃ h : (Ordered.map (id : Bool → Bool)).Compatible,
      (Ordered.map (id : Bool → Bool)).shortMap Λ h = 𝟙 ((Ordered.cells Bool).short Λ) := by
  rw [kept]
  exact ⟨_, CellMap.shortMap_identity _ Λ⟩

end SHIGURE.Diagnostic.CoverExample
