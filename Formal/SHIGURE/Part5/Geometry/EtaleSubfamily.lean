import Formal.SHIGURE.Part5.Geometry.EtaleRootAffine
import Formal.SHIGURE.Part5.Geometry.EtaleCompare

/-!
# 補題D.1・D.6　部分族への制限と任意の基底変更

## Implementation notes

比較射を定めた随伴で可換性を近傍上の切断に戻す。この方法では茎の同型を選ぶ
必要がなく、任意の基底上の射について制限と比較の可換性が分かる。
分裂族での制限は、根の重複を区別する添字集合からではなく、幾何点での相異なる
値の像から関数を引き戻す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat
open SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.SmallEtale

attribute [local instance] hasSheafifyModule

section
variable {Z Y B Z' Y' B' : Scheme.{u}} {p : Z ⟶ B} {q : Y ⟶ B} {g : B' ⟶ B}
  {p' : Z' ⟶ B'} {q' : Y' ⟶ B'} {a : Z' ⟶ Z} {b : Y' ⟶ Y}
  (hp : IsPullback a p' p g) (hq : IsPullback b q' q g)
  (j : Y ⟶ Z) (e : j ≫ p = q) (j' : Y' ⟶ Z') (e' : j' ≫ p' = q')
  (w : j' ≫ a = b ≫ j)

include w in
/-- 補題D.1・D.6 の制限と比較の近傍上の可換性。`e` は基底上の射の条件、
`e'` と `w` はその引き戻しの二つの射影条件。 -/
theorem compareAbove_restrictionAbove (U : B.Etale) :
    compareAbove hq U ≫ restrictionAbove p q j e U =
      restrictionAbove p' q' j' e' ((change g).obj U) ≫ compareAbove hp U := by
  apply (change_isPullback p U).hom_ext
  · rw [Category.assoc, restrictionAbove_fst, compareAbove_fst, Category.assoc,
      compareAbove_fst, ← Category.assoc, restrictionAbove_fst]
  · rw [Category.assoc, restrictionAbove_snd, ← Category.assoc, compareAbove_snd,
      Category.assoc _ (compareAbove hp U), compareAbove_snd,
      ← Category.assoc _ (overBase ((change p').obj ((change g).obj U))).hom,
      restrictionAbove_snd, Category.assoc, Category.assoc, w]

variable (Λ : Type u) [Ring Λ]

include w in
/-- 補題D.1・D.6 の制限と比較の随伴側での可換性。基底上の射とその引き戻しを
指定し、任意の係数環で局所定数関数の前合成を比較する。 -/
theorem restriction_compareAdj :
    restriction p q Λ j e ≫ compareAdj hq Λ =
      compareAdj hp Λ ≫ ((change g).sheafPushforwardContinuous (ModuleCat.{u+1} Λ)
        B.smallEtaleTopology B'.smallEtaleTopology).map (restriction p' q' Λ j' e') := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
  let t : LocallyConstant (above p U.unop) (ULift.{u+1} Λ) := s
  exact congrArg (fun k : above q' ((change g).obj U.unop) ⟶ above p U.unop => t (k z))
    (compareAbove_restrictionAbove hp hq j e j' e' w U.unop)

include w in
/-- 補題D.1・D.6 の順像の制限と標準比較射の自然性。任意の基底変更について
射影条件 `e'` と `w` を満たす引き戻しを使う。これらは `restriction_compare_pullback`
で普遍性から得る。 -/
theorem restriction_compare :
    ((change g).sheafPullback (ModuleCat.{u+1} Λ)
      B.smallEtaleTopology B'.smallEtaleTopology).map (restriction p q Λ j e) ≫ compare hq Λ =
      compare hp Λ ≫ restriction p' q' Λ j' e' :=
  ((change g).sheafAdjunctionContinuous (ModuleCat.{u+1} Λ)
    B.smallEtaleTopology B'.smallEtaleTopology).homEquiv_naturality_right_square
      _ (compareAdj hq Λ) (compareAdj hp Λ) _ (restriction_compareAdj hp hq j e j' e' w Λ)

/-- 補題D.1・D.6 の基底上の射を任意の基底変更で引き戻す。
`j` の基底上の条件 `e` と二つの引き戻し正方形が両射影の両立性を与える。 -/
def restrictionPullback : Y' ⟶ Z' :=
  hp.lift (b ≫ j) q' (by rw [Category.assoc, e, hq.w])

/-- 補題D.1・D.6 の `restrictionPullback` は元の射 `j` と両立する。 -/
theorem restrictionPullback_fst : restrictionPullback hp hq j e ≫ a = b ≫ j :=
  hp.lift_fst _ _ _

/-- 補題D.1・D.6 の `restrictionPullback` は新たな基底上の射である。 -/
theorem restrictionPullback_snd : restrictionPullback hp hq j e ≫ p' = q' :=
  hp.lift_snd _ _ _

/-- 補題D.1・D.6 の制限に対する比較射の自然性。任意の基底変更と基底上の射
だけから、引き戻し後の制限を構成して可換性を得る。 -/
theorem restriction_compare_pullback :
    ((change g).sheafPullback (ModuleCat.{u+1} Λ)
      B.smallEtaleTopology B'.smallEtaleTopology).map (restriction p q Λ j e) ≫ compare hq Λ =
      compare hp Λ ≫ restriction p' q' Λ (restrictionPullback hp hq j e)
        (restrictionPullback_snd hp hq j e) :=
  restriction_compare hp hq j e _ _ (restrictionPullback_fst hp hq j e) Λ

end

/-- 補題D.1 の部分族の閉埋込みに沿う茎の制限。本文の任意の添字埋め込みについて、
相異なる値の集合の包含に沿う前合成となる。係数環と幾何点の体の関係は仮定しない。 -/
theorem splitStalk_restrict {A Ω : Type u} [CommRing A] [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A)) (Λ : Type u) [Ring Λ]
    {I I' : Type*} [Fintype I] [Fintype I'] (f : I → A) (e : I' ↪ I)
    (s : stalk x (direct (projection (split f)) Λ).val) :
    splitStalk x Λ (f ∘ e) ((point x).presheafFiber.map
      (restriction (projection (split f)) (projection (split (f ∘ e))) Λ
        (inclusion (split_dvd_split f e)) (inclusion_projection (split_dvd_split f e))).val s) =
      splitStalk x Λ f s ∘ Set.inclusion (Set.range_comp_subset_range e (atPoint x ∘ f)) := by
  funext a
  rw [Function.comp_apply, splitStalk_apply, splitStalk_apply, affineStalk_restrict]
  rfl

end SHIGURE.SmallEtale
