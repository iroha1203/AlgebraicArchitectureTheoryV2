import Formal.SHIGURE.Part5.Geometry.EtaleSubfamily

/-!
# 命題D.9・定理16.32　冪零閉埋め込みと根の順像定数層

## Implementation notes

定義イデアル層の台から全射性を導き、閉埋め込みと全射性が任意の基底変更で保たれる
ことを使う。これにより番号付け被覆への引き戻しにも同じ補題を適用できる。
各試験スキーム上の同相に沿う局所定数関数の引き戻しを使い、補題D.6 の制限射
そのものが同型と分かる。スキームの切断の持ち上げは必要としない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R Z U' R' Z' : Scheme.{u}}

/-- 命題D.9 の閉埋め込みの全射性。本文の冪零性から定義イデアル層の台が
全体になり、閉埋め込みの像がその台に一致する。 -/
theorem surjective_of_isNilpotent_ker (i : R ⟶ Z) [IsClosedImmersion i]
    (hn : IsNilpotent i.ker) : Surjective i := by
  obtain ⟨n, hn⟩ := hn
  have hz : i.ker ^ (n + 1) = 0 := by
    apply Scheme.IdealSheafData.ext
    rw [Scheme.IdealSheafData.ideal_pow, pow_succ, ← Scheme.IdealSheafData.ideal_pow, hn]
    exact zero_mul _
  have hs : i.ker.support = ⊤ := by
    rw [← Scheme.IdealSheafData.support_pow_succ i.ker n, hz,
      Scheme.IdealSheafData.zero_eq_bot, Scheme.IdealSheafData.support_bot]
  rw [surjective_iff, ← Set.range_eq_univ, ← i.isClosedEmbedding.isClosed_range.closure_eq,
    ← Scheme.Hom.support_ker, hs]
  rfl

/-- 命題D.9 の閉埋め込みを任意の射に沿って引き戻すと台は同相になる。
全射性は元の冪零閉埋め込みでは `surjective_of_isNilpotent_ker` から得る。 -/
theorem isHomeomorph_of_isPullback {b : R' ⟶ R} {j : R' ⟶ Z'} {i : R ⟶ Z} {a : Z' ⟶ Z}
    (h : IsPullback b j i a) [IsClosedImmersion i] [Surjective i] : IsHomeomorph j := by
  haveI : IsClosedImmersion j := MorphismProperty.of_isPullback h inferInstance
  haveI : Surjective j := MorphismProperty.of_isPullback h inferInstance
  exact isHomeomorph_iff_isEmbedding_surjective.mpr ⟨j.isClosedEmbedding.isEmbedding, j.surjective⟩

/-- 命題D.9 の番号付け被覆への制限で使う `restrictionPullback` の普遍性。
補題D.6 の基底変更正方形二つと基底上の射の条件だけで成り立つ。 -/
theorem isPullback_restrictionPullback {p : Z ⟶ U} {q : R ⟶ U} {g : U' ⟶ U}
    {p' : Z' ⟶ U'} {q' : R' ⟶ U'} {a : Z' ⟶ Z} {b : R' ⟶ R}
    (hp : IsPullback a p' p g) (hq : IsPullback b q' q g) (i : R ⟶ Z) (hi : i ≫ p = q) :
    IsPullback b (restrictionPullback hp hq i hi) i a := by
  refine IsPullback.of_bot ?_ (restrictionPullback_fst hp hq i hi).symm hp
  rw [restrictionPullback_snd, hi]
  exact hq

/-- 命題D.9 の étale 試験スキーム上の同相。基底上の閉埋め込みの全射性は
`surjective_of_isNilpotent_ker` と基底変更で保証される。 -/
theorem isHomeomorph_restrictionAbove (p : Z ⟶ U) (q : R ⟶ U) (i : R ⟶ Z)
    (hi : i ≫ p = q) [IsClosedImmersion i] [Surjective i] (T : U.Etale) :
    IsHomeomorph (restrictionAbove p q i hi T) := by
  apply isHomeomorph_of_isPullback (i := i) (b := (overBase ((change q).obj T)).hom)
    (a := (overBase ((change p).obj T)).hom)
  apply IsPullback.flip
  refine IsPullback.of_right ?_ (restrictionAbove_snd p q i hi T) (change_isPullback p T)
  rw [restrictionAbove_fst, hi]
  exact change_isPullback q T

/-- 命題D.9 の順像定数層の同型。本文の任意の診断係数環について、全射な
閉埋め込みへの制限は各近傍で同型である。全射性は `surjective_of_isNilpotent_ker`
から得られ、番号付け被覆上でも保たれる。 -/
theorem isIso_restriction (p : Z ⟶ U) (q : R ⟶ U) (Λ : Type u) [Ring Λ]
    (i : R ⟶ Z) (hi : i ≫ p = q) [IsClosedImmersion i] [Surjective i] :
    IsIso (restriction p q Λ i hi) := by
  rw [← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _), NatTrans.isIso_iff_isIso_app]
  intro T
  change IsIso ((restriction p q Λ i hi).val.app (Opposite.op T.unop))
  rw [restriction_app]
  exact (LocallyConstant.congrLeftₗ (Z := ULift.{u+1} Λ) Λ
    ((isHomeomorph_restrictionAbove p q i hi T.unop).homeomorph _).symm).toModuleIso.isIso_hom

end SHIGURE.Diagnostic.Numbering
