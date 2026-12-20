import Formal.SHIGURE.Part5.Geometry.RootSystem
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# 定理16.9　診断複体に作用する茎と逆像の加法性

## Implementation notes

構成16.8 の有限直和と微分の交代和を同時に移すため、
各成分の加法性を個別に仮定せず、茎と逆像の有限余極限の保存を使う。
`Functor.mapBiproduct` と `Functor.mapHomologicalComplex` の両方に使えるよう
`RootFamily` 内で小 étale site の加群層に対する加法性を登録する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat
open SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

attribute [local instance] hasSheafifyModule hasBinaryBiproducts_of_finite_biproducts

variable {B B' : Scheme.{u}} (g : B' ⟶ B) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ B) (Λ : Type u) [Ring Λ]

attribute [local instance] moduleWEqualsLocallyBijective forget_preservesFilteredColimits in
/-- 定理16.9 の茎の計算用。本文の幾何点と係数環から、
補題D.1 の層化と局所全単射性の判定を用いて有限余極限の保存を得る。 -/
scoped instance sheafFiberAdditive :
    ((point x).sheafFiber (A := ModuleCat.{u+1} Λ)).Additive := by
  apply rightExactFunctor_le_additiveFunctor
  exact (rightExactFunctor_iff _).mpr inferInstance

/-- 定理16.9 で複体を零延長した際の零射の保存。
本文の幾何点と係数環に `sheafFiberAdditive` を適用する。
茎を前層の余極限に展開すると加群の宇宙が決まらないため、加法性から直接得る。 -/
scoped instance sheafFiberPreservesZeroMorphisms :
    ((point x).sheafFiber (A := ModuleCat.{u+1} Λ)).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

/-- 定理16.9 の基底変更用。本文の任意の射と係数環に対し、
補題D.1 の層化から得た逆像と順像の随伴を使う。 -/
scoped instance sheafPullbackAdditive :
    ((change g).sheafPullback (ModuleCat.{u+1} Λ)
      B.smallEtaleTopology B'.smallEtaleTopology).Additive := by
  haveI := ((change g).sheafAdjunctionContinuous (ModuleCat.{u+1} Λ)
    B.smallEtaleTopology B'.smallEtaleTopology).isLeftAdjoint
  apply rightExactFunctor_le_additiveFunctor
  exact (rightExactFunctor_iff _).mpr inferInstance

end SHIGURE.Diagnostic.RootFamily
