import Formal.SHIGURE.Part5.Arithmetic.IntegerLoops
import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-!
# 例16.30　固定操作と許可範囲

## Implementation notes

構成11.2 の閉部分表示に頂点と二つの固定辺を残す。面の両経路に変更可能な
辺 `e` が現れるので、面は固定しない。`e` を常に許す辺に分類すると
候補名による指定が失われるため、定義11.4 の候補集合を単集合とし、
全候補の許可を `Set.univ` で表す。
-/

noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine

/-- 例16.30 の固定閉部分表示。全ての辺の両端は本文の唯一の頂点に一致する。 -/
def fixed : Closed cells where
  vertices := Set.univ
  edges := {loop .a, loop .r}
  faces := ∅
  triples := ∅
  edge _ _ := ⟨Set.mem_univ _, Set.mem_univ _⟩
  face _ h := False.elim h
  triple _ h := False.elim h

/-- 例16.30 の `fixed` に含まれる辺を、本文の三つのループ名のうち二つで特徴づける。 -/
theorem fixed_iff (d : Edge (Quiver.SingleObj Name)) :
    d ∈ fixed.edges ↔ d = loop .a ∨ d = loop .r := Iff.rfl

/-- 例16.30 の許可範囲のデータ。候補と固定辺の非交差はループ名の相異から従う。 -/
def design : Layout cells where
  P := fixed
  candidates := {loop .e}
  outside := by
    intro d hd
    obtain rfl := Set.mem_singleton_iff.mp hd
    rw [fixed_iff]
    rintro (h | h) <;> cases h

/-- 例16.30 の `design` の候補判定。本文の任意の辺に対して候補名は `e` に限る。 -/
theorem candidate_iff (d : Edge (Quiver.SingleObj Name)) :
    d ∈ design.candidates ↔ d = loop .e := Iff.rfl

/-- 例16.30 の三辺を尽くす `edges` から、候補外で常に許される辺がないことを導く。 -/
theorem always_empty : design.always = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro d hd
  rcases edges d with h | h | h
  · exact hd.1 ((fixed_iff d).mpr (.inl h))
  · exact hd.1 ((fixed_iff d).mpr (.inr h))
  · exact hd.2 ((candidate_iff d).mpr h)

/-- 例16.30 の任意の基準操作と面比較に対し、固定面がないので構成11.2 の条件が成り立つ。 -/
theorem fixed_frame {t : ℤ} (H : Frame cells (choice t)) : fixed.Fixed H :=
  fun _ h => False.elim h

/-- 例16.30 の固定平行移動量 `t` に対し、頂点を固定したため再同定の群は自明である。 -/
theorem C0_eq_bot (t : ℤ) : design.C0 (choice t) Set.univ = ⊥ := by
  apply le_bot_iff.mp
  intro b hb
  exact AddSubgroup.mem_bot.mpr (funext fun v => congrFun hb.1 ⟨v, Set.mem_univ _⟩)

/-- 例16.30 の任意の平行移動量 `t` と辺補正 `h` に対する式 (11.4)。
全候補を許すと `e` の成分は自由で、二つの固定操作だけに零条件が残る。 -/
theorem mem_C1_iff (t : ℤ) (h : (choice t).C1) :
    h ∈ design.C1 (choice t) Set.univ ↔ h (loop .a) = 0 ∧ h (loop .r) = 0 := by
  rw [Layout.mem_C1]
  constructor
  · intro hx
    exact ⟨congrFun hx.1 ⟨loop .a, Or.inl rfl⟩, congrFun hx.1 ⟨loop .r, Or.inr rfl⟩⟩
  · intro hx
    refine ⟨?_, fun e he => (he (Set.mem_univ e)).elim⟩
    change fixed.cut1 (choice t) h = 0
    funext ⟨d, hd⟩
    rcases (fixed_iff d).mp hd with rfl | rfl
    · exact hx.1
    · exact hx.2

/-- 例16.30 の任意の固定平行移動量 `t` で、固定面がないため面の係数は制限されない。 -/
theorem C2_eq_top (t : ℤ) : design.C2 (choice t) = ⊤ := by
  apply top_le_iff.mp
  intro z _
  change fixed.cut2 (choice t) z = 0
  funext f
  exact False.elim f.property

end SHIGURE.Ariadne.IntegerAffine
