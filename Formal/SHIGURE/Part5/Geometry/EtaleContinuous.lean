import Formal.SHIGURE.Part5.Geometry.EtaleGerm
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# 補題D.1　小 étale site の基底変更と連続性

## Implementation notes

補題D.1 の標準比較射に使う逆像を構成するため、mathlib の小 étale site の間で
スキームのファイバー積を取る。大きい site への変更では対象が基底上 étale である
条件を失うため、`MorphismProperty.Over.pullback` を用いる。被覆の保存は各点で調べ、
切断の両立性には有限極限の保存を使う。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u w
namespace SHIGURE.SmallEtale
variable {B B' : Scheme.{u}} (g : B' ⟶ B)

/-- 補題D.1 の任意の基底射に沿って étale 近傍を引き戻す関手。 -/
def change : B.Etale ⥤ B'.Etale := MorphismProperty.Over.pullback @Etale ⊤ g

/-- 補題D.1 の基底変更で、引き戻した近傍から元の近傍への射影を与える。 -/
def changeFst (U : B.Etale) : (overBase ((change g).obj U)).left ⟶ (overBase U).left :=
  pullback.fst (overBase U).hom g

/-- 補題D.1 の基底射と étale 近傍から得られる二つの射影の普遍性。 -/
theorem change_isPullback (U : B.Etale) :
    IsPullback (changeFst g U) (overBase ((change g).obj U)).hom (overBase U).hom g :=
  IsPullback.of_hasPullback (overBase U).hom g

/-- 補題D.1 の基底変更では、近傍の間の射も射影に沿った引き戻しになる。 -/
theorem change_map_isPullback {V U : B.Etale} (f : V ⟶ U) :
    IsPullback (changeFst g V) ((Scheme.Etale.forget B').map ((change g).map f)).left
      ((Scheme.Etale.forget B).map f).left (changeFst g U) := by
  refine IsPullback.of_bot ?_ ?_ (change_isPullback g U)
  · rw [Over.w, Over.w]
    exact change_isPullback g V
  · exact (pullback.lift_fst _ _ _).symm

/-- 補題D.1 の任意の基底射について、引き戻した étale 被覆は再び全点を覆う。 -/
theorem change_coverPreserving :
    CoverPreserving B.smallEtaleTopology B'.smallEtaleTopology (change g) where
  cover_preserve {U S} hS := by
    unfold Scheme.smallEtaleTopology at hS ⊢
    rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology] at hS ⊢
    have covers := (Scheme.mem_toGrothendieck_smallPretopology (P := @Etale) (Q := @Etale)
      (S := B) U S).mp hS
    refine (Scheme.mem_toGrothendieck_smallPretopology (P := @Etale) (Q := @Etale)
      (S := B') ((change g).obj U) (S.functorPushforward (change g))).mpr ?_
    intro x
    obtain ⟨V, f, y, hf, hEt, he⟩ := covers (changeFst g U x)
    have sq := change_map_isPullback g f
    obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback sq y x he
    exact ⟨(change g).obj V, (change g).map f, z, S.image_mem_functorPushforward _ hf,
      MorphismProperty.of_isPullback (P := @Etale) sq hEt, hz⟩

/-- 補題D.1 の任意の基底射に沿う関手の連続性。有限極限の保存は
`MorphismProperty.Over.pullback` の既存の instance から従う。 -/
instance change_isContinuous :
    Functor.IsContinuous.{w} (change g) B.smallEtaleTopology B'.smallEtaleTopology := by
  letI : HasFiniteLimits (MorphismProperty.Over @Etale ⊤ B) :=
    hasFiniteLimits_of_hasTerminal_and_pullbacks
  letI : RepresentablyFlat (change g) :=
    flat_of_preservesFiniteLimits (MorphismProperty.Over.pullback @Etale ⊤ g)
  exact Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfFlat _ _) (change_coverPreserving g)

end SHIGURE.SmallEtale
