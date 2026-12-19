import Formal.SHIGURE.Part5.Diagnostics.GlueArea

/-!
# 定理16.24　和集合への貼り合わせと実セル交差への差制限

## Implementation notes

式 (16.24a) の各次数で、定義16.1 の頂点・辺・面を一つの型 `X` で扱う。
支持 `C` とラベルの値集合 `D` から得る部分型を保ち、`Area.part` と `Area.meet` の
`Family` の座標を直接読む。領域の共通部分で選び直すと、別の点で両側に見えるセルを失う。
点ごとの議論に除法は不要なので、本文の体を含む可換環上で示す。
零延長は各次数の線形切断として構成する。微分との可換性は切断には要求しない。
-/

universe i u v r

noncomputable section

namespace SHIGURE.Diagnostic.Gluing

variable {I : Type i} {X : Type u} {T : Type v}
    (C : X → Set T) (A B : Set T) (D : I → Set T) (Λ : Type r)

/-- 式 (16.24a) の一領域の関数。定義16.1 の支持とラベルの値集合でセルを選ぶ。 -/
abbrev Values := ∀ l, {x // Area.Seen (C x) A (D l)} → Λ

/-- 式 (16.24a) の交差の関数。定理16.24 の二つの点は同じラベルを持つ。 -/
abbrev Overlap :=
  ∀ l, {x // ∃ t, t ∈ (C x ∩ A) ×ˢ (C x ∩ B) ∧ t ∈ D l ×ˢ D l} → Λ

variable [CommRing Λ]

/-- 式 (16.24a) の制限の組。和集合での可視性を `Area.union_iff` から得る。 -/
def diagonal : Values C (A ∪ B) D Λ →ₗ[Λ] Values C A D Λ × Values C B D Λ where
  toFun z := (fun l x => z l ⟨x.val, (Area.union_iff ..).mpr (.inl x.property)⟩,
              fun l x => z l ⟨x.val, (Area.union_iff ..).mpr (.inr x.property)⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 式 (16.24a) の `diagonal` の左成分。左の領域で選んだセルをそのまま評価する。 -/
theorem diagonal_fst_apply (z : Values C (A ∪ B) D Λ) (l : I)
    (x : {x // Area.Seen (C x) A (D l)}) :
    (diagonal C A B D Λ z).1 l x =
      z l ⟨x.val, (Area.union_iff ..).mpr (.inl x.property)⟩ := rfl

/-- 式 (16.24a) の `diagonal` の右成分。右の領域で選んだセルをそのまま評価する。 -/
theorem diagonal_snd_apply (z : Values C (A ∪ B) D Λ) (l : I)
    (x : {x // Area.Seen (C x) B (D l)}) :
    (diagonal C A B D Λ z).2 l x =
      z l ⟨x.val, (Area.union_iff ..).mpr (.inr x.property)⟩ := rfl

/-- 式 (16.24a) の差制限。実セル交差から両方の可視性を `Area.meet_iff` で得る。 -/
def diff : Values C A D Λ × Values C B D Λ →ₗ[Λ] Overlap C A B D Λ where
  toFun z l x :=
    z.1 l ⟨x.val, ((Area.meet_iff ..).mp x.property).1⟩ -
    z.2 l ⟨x.val, ((Area.meet_iff ..).mp x.property).2⟩
  map_add' _ _ := by
    funext l x
    exact add_sub_add_comm _ _ _ _
  map_smul' _ _ := by
    funext l x
    exact (mul_sub _ _ _).symm

/-- 式 (16.24a) の `diff` の評価式。実際に両領域に属するセルで差を取る。 -/
theorem diff_apply (z : Values C A D Λ × Values C B D Λ) (l : I)
    (x : {x // ∃ t, t ∈ (C x ∩ A) ×ˢ (C x ∩ B) ∧ t ∈ D l ×ˢ D l}) :
    diff C A B D Λ z l x =
      z.1 l ⟨x.val, ((Area.meet_iff ..).mp x.property).1⟩ -
      z.2 l ⟨x.val, ((Area.meet_iff ..).mp x.property).2⟩ := rfl

/-- 式 (16.24a) の左端の単射性。和集合の各セルは少なくとも片方で見える。 -/
theorem diagonal_injective : Function.Injective (diagonal C A B D Λ) := by
  intro z w h
  funext l x
  rcases (Area.union_iff ..).mp x.property with ha | hb
  · exact congrFun (congrFun (congrArg Prod.fst h) l) ⟨x.val, ha⟩
  · exact congrFun (congrFun (congrArg Prod.snd h) l) ⟨x.val, hb⟩

/-- 式 (16.24a) の中央の完全性。差が零なら左を優先した貼り合わせが右にも一致する。 -/
theorem diagonal_diff_exact : Function.Exact (diagonal C A B D Λ) (diff C A B D Λ) := by
  classical
  intro z
  constructor
  · intro h
    let w : Values C (A ∪ B) D Λ := fun l x =>
      if ha : Area.Seen (C x.val) A (D l) then z.1 l ⟨x.val, ha⟩
      else z.2 l ⟨x.val, ((Area.union_iff ..).mp x.property).resolve_left ha⟩
    refine ⟨w, Prod.ext ?_ ?_⟩
    · funext l x
      rw [diagonal_fst_apply]
      exact dif_pos x.property
    · funext l x
      rw [diagonal_snd_apply]
      by_cases ha : Area.Seen (C x.val) A (D l)
      · dsimp only [w]
        rw [dif_pos ha]
        exact sub_eq_zero.mp (congrFun (congrFun h l)
          ⟨x.val, (Area.meet_iff ..).mpr ⟨ha, x.property⟩⟩)
      · exact dif_neg ha
  · rintro ⟨w, rfl⟩
    funext l x
    rw [diff_apply, diagonal_fst_apply, diagonal_snd_apply]
    exact sub_self _

open scoped Classical

/-- 式 (16.24a) の次数ごとの切断。左で選ばれたセルが右でも見える場合だけ交差を読む。 -/
def zeroExtend : Overlap C A B D Λ →ₗ[Λ] Values C A D Λ × Values C B D Λ where
  toFun z := (fun l x => if hb : Area.Seen (C x.val) B (D l) then
    z l ⟨x.val, (Area.meet_iff ..).mpr ⟨x.property, hb⟩⟩ else 0, 0)
  map_add' z w := by
    refine Prod.ext ?_ (zero_add _).symm
    funext l x
    by_cases hb : Area.Seen (C x.val) B (D l) <;>
      simp only [Prod.fst_add, Pi.add_apply, hb, ↓reduceDIte, zero_add]
  map_smul' a z := by
    refine Prod.ext ?_ (smul_zero _).symm
    funext l x
    by_cases hb : Area.Seen (C x.val) B (D l) <;>
      simp only [Prod.smul_fst, Pi.smul_apply, RingHom.id_apply, hb, ↓reduceDIte, smul_zero]

/-- 式 (16.24a) の `zeroExtend` の左成分。右での可視性により交差上の値か零を返す。 -/
theorem zeroExtend_fst_apply (z : Overlap C A B D Λ) (l : I)
    (x : {x // Area.Seen (C x) A (D l)}) :
    (zeroExtend C A B D Λ z).1 l x = if hb : Area.Seen (C x.val) B (D l) then
      z l ⟨x.val, (Area.meet_iff ..).mpr ⟨x.property, hb⟩⟩ else 0 := rfl

/-- 式 (16.24a) の `zeroExtend` は右に零関数を置く。 -/
theorem zeroExtend_snd (z : Overlap C A B D Λ) : (zeroExtend C A B D Λ z).2 = 0 := rfl

/-- 式 (16.24a) の切断恒等式。交差の点の組から右の可視性が得られる。 -/
theorem diff_zeroExtend (z : Overlap C A B D Λ) :
    diff C A B D Λ (zeroExtend C A B D Λ z) = z := by
  funext l x
  rw [diff_apply, zeroExtend_fst_apply, zeroExtend_snd,
    dif_pos ((Area.meet_iff ..).mp x.property).2]
  exact sub_zero _

/-- 式 (16.24a) の右端の全射性。各次数で `zeroExtend` が原像を与える。 -/
theorem diff_surjective : Function.Surjective (diff C A B D Λ) :=
  fun z => ⟨zeroExtend C A B D Λ z, diff_zeroExtend C A B D Λ z⟩

end SHIGURE.Diagnostic.Gluing
