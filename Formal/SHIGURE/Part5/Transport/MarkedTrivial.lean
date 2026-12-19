import Formal.SHIGURE.Part5.Transport.MarkedPair
import Formal.SHIGURE.Part5.Transport.MarkedPreserve

/-!
# 例15.9　第二例の反映と持ち上げ不能

## Implementation notes

本文のファイバーの大きさの違いを、異なる二点 1, 2 の行き先で調べる。
これで全置換の列挙を避け、定義15.7 の可換式が各点を固定する理由を追える。
反映と持ち上げには定理15.8 を同じ比較 `second` と準同型 `project second` に適用する。
-/

open CategoryTheory

namespace SHIGURE.Transport.Normalization.Marked.Triple

/-- 例15.9 第二例の中心化群の計算。定義15.7 の可換式と自己同型の単射性により、
2 の像とその冪等射による像は異なる。この条件を満たす点は 2 のみ。 -/
theorem central_pair_eq_bot : central pair = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro a ha
  let f : Fin 3 → Fin 3 := a.hom
  let e : Fin 3 → Fin 3 := pair.point.p
  have inj : Function.Injective f :=
    Function.LeftInverse.injective (g := (show Fin 3 → Fin 3 from a.inv))
      (fun i => congrFun a.hom_inv_id i)
  have comm (i : Fin 3) : e (f i) = f (e i) :=
    congrFun ((mem_central pair a).mp ha) i
  have h21 : e (f 2) = f 1 := comm 2
  have h2 : f 2 = 2 := by
    have only_two : ∀ i : Fin 3, e i ≠ i → i = 2 := by decide
    exact only_two (f 2) (fun h => (by decide : (1 : Fin 3) ≠ 2) (inj (h21.symm.trans h)))
  have h1 : f 1 = 1 := h21.symm.trans (congrArg e h2)
  have h0 : f 0 = 0 := by
    have only_zero : ∀ i : Fin 3, e i = i → i ≠ 1 → i = 0 := by decide
    exact only_zero (f 0) (comm 0) fun h =>
      (by decide : (0 : Fin 3) ≠ 1) (inj (h.trans h1.symm))
  apply Iso.ext
  change f = id
  funext i
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

/-- 例15.9 第二例の G は両端とも `central_pair_eq_bot` が適用できるため自明。 -/
theorem second_G_subsingleton : Subsingleton (G second) := by
  change Subsingleton (central pair × central pair)
  rw [central_pair_eq_bot]
  infer_instance

/-- 例15.9 第二例の Γ の自明性を、定義15.7 の G の自明性から得る。 -/
theorem compatible_second_eq_bot : compatible second = ⊥ := by
  letI := second_G_subsingleton
  exact (compatible second).eq_bot_of_subsingleton

/-- 例15.9 第二例の反映。定義15.7 の G は自明なので二つの部分群は一致する。 -/
theorem second_reflection :
    (observed second).comap (project second) = compatible second := by
  letI := second_G_subsingleton
  exact Subsingleton.elim _ _

/-- 例15.9 第二例の反映に定理15.8 を適用して核の包含と像の等号を得る。 -/
theorem second_reflection_conditions :
    (project second).ker ≤ compatible second ∧
      (compatible second).map (project second) = observed second ⊓ (project second).range :=
  (Lifting.comap_eq_iff _ _ _).mp second_reflection

/-- 例15.9 第二例の同時交換は G 全体の像にも属さない。非自明性は `exchange_ne` による。 -/
theorem exchange_not_mem_range : (exchange, exchange) ∉ (project second).range := by
  rintro ⟨g, hg⟩
  letI := second_G_subsingleton
  rw [Subsingleton.elim g 1, map_one] at hg
  exact exchange_ne (congrArg Prod.fst hg.symm)

/-- 例15.9 第二例の持ち上げ不能。定理15.8 の存在判定に `exchange_mem` の交換を指定する。 -/
theorem exchange_no_lift :
    ¬ ∃ g, projectCompatible second g = ⟨(exchange, exchange), exchange_mem⟩ := by
  rw [exists_projectCompatible_eq_iff]
  rintro ⟨g, _, hg⟩
  exact exchange_not_mem_range ⟨g, hg⟩

/-- 例15.9 第二例の非全射性。持ち上げ不能な交換が §15.5 の全射仮定を破る。 -/
theorem second_not_surjective : ¬ Function.Surjective (projectCompatible second) :=
  fun h => exchange_no_lift (h ⟨(exchange, exchange), exchange_mem⟩)

end SHIGURE.Transport.Normalization.Marked.Triple
