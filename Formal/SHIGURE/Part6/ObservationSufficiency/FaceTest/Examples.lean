import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Point

/-!
# 20.6 節の検査例　面の有無による安全性の変化

## Implementation notes

ループと一点が見える範囲では、粗側の一次入力は零、細側の零次微分も零になる。
面を置いた場合の交代和を実際に計算し、面がなければ全支持にある定数 1 の
辺関数を持ち上げられないことを示す。
-/

namespace SHIGURE.LawSupport.FaceTest.Example

open Diagnostic

variable (k : Type*) [Field k]

/-- 頂点が高々一つの系を辺のない系へ送った場合、閉元が全て零ならば、
かつそのときに限り、一次比較は全単射。 -/
theorem point_iff {K M : Cells} [Subsingleton K.V] [IsEmpty M.E]
    (m : CellMap K M) (hm : m.Compatible) :
    Function.Bijective (comparison k m hm) ↔ ∀ z, d₁ k K z = 0 → z = 0 := by
  have hi : Reflects k m := fun _ _ => ⟨0, Subsingleton.elim _ _⟩
  rw [comparison_iff, and_iff_right hi]
  constructor
  · intro h z hz
    obtain ⟨t, ht⟩ := h z hz
    have ha := ((system_eq k m t z).mp ht).1
    have h₀ : d₀ k K (left k K.V M.E t) = 0 := by
      funext e
      rw [d₀_eq, Cells.d0_apply, Subsingleton.elim (K.t e) (K.s e), sub_self]
      rfl
    rw [h₀, Subsingleton.elim (right k K.V M.E t) 0, map_zero, add_zero] at ha
    exact ha.symm
  · intro h z hz
    rw [h z hz, map_zero]
    exact ⟨0, map_zero _⟩

/-- 一点へ縮約するループについて、各支持での一次比較の全単射性を閉元で判定する。 -/
theorem at_iff (F : Type) [Fintype F] (A : Set Unit) :
    Function.Bijective ((data F).one k A) ↔
      ∀ z, d₁ k ((data F).fineCells A) z = 0 → z = 0 := by
  let P := data F
  letI : Subsingleton (P.fineCells (P.ρ ⁻¹' A)).V :=
    ⟨fun _ _ => Subtype.ext (Subsingleton.elim (_ : Unit) _)⟩
  letI : IsEmpty (P.coarseCells A).E := ⟨fun e => Empty.elim e.val⟩
  exact point_iff k (P.cells.visibleMap P.left_mono P.right_mono P.maps
      (Set.mapsTo_preimage P.ρ A))
    (P.compatible.visibleMap P.left_mono P.right_mono P.maps (Set.mapsTo_preimage P.ρ A))

/-- 面が一つある場合には、辺関数の値がそのまま面での交代和。全支持で安全。 -/
theorem filled_safe : (data Unit).Safe k := by
  intro A
  apply (at_iff k Unit A).mpr
  intro z hz
  funext e
  let f : ((data Unit).fineCells A).F := ⟨(), e.property⟩
  have he := congrFun hz f
  change z e - z e + z e = 0 at he
  rwa [sub_self, zero_add] at he

/-- 面がない場合の全支持で定数 1 の辺関数は非零の閉元。 -/
theorem bare_fails : ¬ Function.Bijective ((data Empty).one k Set.univ) := by
  intro h
  let e : ((data Empty).fineCells Set.univ).E := ⟨(), (), trivial, trivial⟩
  have hz : d₁ k ((data Empty).fineCells Set.univ) (fun _ => 1) = 0 :=
    funext fun f => Empty.elim f.val
  exact one_ne_zero (congrFun ((at_iff k Empty Set.univ).mp h _ hz) e)

/-- 支持全体での可視制限。 -/
def fullMap (F : Type) [Fintype F] :=
  let P := data F
  P.cells.visibleMap P.left_mono P.right_mono P.maps (Set.mapsTo_preimage P.ρ Set.univ)

/-- 支持全体の可視制限は整合する。 -/
theorem fullMap_compatible (F : Type) [Fintype F] : (fullMap F).Compatible :=
  let P := data F
  P.compatible.visibleMap P.left_mono P.right_mono P.maps (Set.mapsTo_preimage P.ρ Set.univ)

/-- 面がある場合は二つの包含 `Lifts` がどちらも成り立つ。 -/
theorem filled_conditions : Reflects k (fullMap Unit) ∧ Reaches k (fullMap Unit) :=
  (comparison_iff k _ (fullMap_compatible Unit)).mp (filled_safe k Set.univ)

/-- 面を除くと、細側の閉元についての包含 `Lifts` だけが破れる。 -/
theorem bare_conditions : Reflects k (fullMap Empty) ∧ ¬ Reaches k (fullMap Empty) := by
  letI : IsEmpty ((data Empty).coarseCells Set.univ).E := ⟨fun e => Empty.elim e.val⟩
  have hi : Reflects k (fullMap Empty) := fun _ _ => ⟨0, Subsingleton.elim _ _⟩
  exact ⟨hi, fun h => bare_fails k ((comparison_iff k _ (fullMap_compatible Empty)).mpr ⟨hi, h⟩)⟩

end SHIGURE.LawSupport.FaceTest.Example
