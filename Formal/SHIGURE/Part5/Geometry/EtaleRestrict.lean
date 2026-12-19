import Formal.SHIGURE.Part5.Geometry.EtaleFiber

/-!
# 補題D.1　順像の制限と幾何ファイバー

## Implementation notes

部分族の閉埋込みによる制限は、基底上の射に沿う局所定数関数の前合成で実現する。
閉埋込みや有限性はこの操作には不要なので、値集合の計算から独立に定義する。
両方の小 site を直接比較する代わりに、基底の同じ近傍上に引き戻して射影で検査する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale

variable {B Y Z W : Scheme.{u}} (p : Z ⟶ B) (q : Y ⟶ B) (Λ : Type u) [Ring Λ]
  (i : Y ⟶ Z) (h : i ≫ p = q)

/-- 補題D.1 の部分族への制限に使う、任意の近傍上の射。
基底上にある条件 `h` により二つの射影が両立する。 -/
def restrictionAbove (U : B.Etale) : above q U ⟶ above p U :=
  (change_isPullback p U).lift (changeFst q U) ((overBase ((change q).obj U)).hom ≫ i)
    (by rw [Category.assoc, h, (change_isPullback q U).w])

/-- 補題D.1 の `restrictionAbove` は基底の近傍への射影を保つ。 -/
theorem restrictionAbove_fst (U : B.Etale) :
    restrictionAbove p q i h U ≫ changeFst p U = changeFst q U :=
  (change_isPullback p U).lift_fst _ _ _

/-- 補題D.1 の `restrictionAbove` を第二射影に沿って読むと、元の射 `i` を得る。 -/
theorem restrictionAbove_snd (U : B.Etale) :
    restrictionAbove p q i h U ≫ (overBase ((change p).obj U)).hom =
      (overBase ((change q).obj U)).hom ≫ i :=
  (change_isPullback p U).lift_snd _ _ _

/-- 補題D.1 の `restrictionAbove` は恒等射を保つ。射影による一意性を使う。 -/
theorem restrictionAbove_id (U : B.Etale) :
    restrictionAbove p p (𝟙 Z) (Category.id_comp p) U = 𝟙 _ := by
  apply (change_isPullback p U).hom_ext
  · rw [restrictionAbove_fst, Category.id_comp]
  · rw [restrictionAbove_snd]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- 補題D.1 の `restrictionAbove` の合成則。二段の部分族を表す基底上の射に適用する。 -/
theorem restrictionAbove_comp (r : W ⟶ B) (j : W ⟶ Y) (k : j ≫ q = r) (U : B.Etale) :
    restrictionAbove q r j k U ≫ restrictionAbove p q i h U =
      restrictionAbove p r (j ≫ i) (by rw [Category.assoc, h, k]) U := by
  apply (change_isPullback p U).hom_ext
  · rw [Category.assoc, restrictionAbove_fst, restrictionAbove_fst, restrictionAbove_fst]
  · rw [Category.assoc, restrictionAbove_snd, ← Category.assoc, restrictionAbove_snd,
      restrictionAbove_snd, Category.assoc]

/-- 補題D.1 の `restrictionAbove` は étale 近傍の細分と可換。
自然性に使う二つの正方形は `change_map_isPullback` から得る。 -/
theorem restrictionAbove_naturality {U V : B.Etale} (f : U ⟶ V) :
    restrictionAbove p q i h U ≫ ((Scheme.Etale.forget Z).map ((change p).map f)).left =
      ((Scheme.Etale.forget Y).map ((change q).map f)).left ≫ restrictionAbove p q i h V := by
  apply (change_isPullback p V).hom_ext
  · rw [Category.assoc, ← (change_map_isPullback p f).w, ← Category.assoc,
      restrictionAbove_fst, Category.assoc, restrictionAbove_fst, (change_map_isPullback q f).w]
  · rw [Category.assoc, Over.w, restrictionAbove_snd, Category.assoc,
      restrictionAbove_snd, ← Category.assoc, Over.w]

/-- 補題D.1 の部分族への制限を与える順像の層射。
任意の診断係数環について、基底上の射 `i` への前合成を各近傍で取る。 -/
def restriction : direct p Λ ⟶ direct q Λ where
  val := {
    app := fun U => ModuleCat.ofHom (LocallyConstant.comapₗ Λ
      ⟨restrictionAbove p q i h U.unop, (restrictionAbove p q i h U.unop).continuous⟩)
    naturality := by
      intro U V f
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
      let t : LocallyConstant (above p U.unop) (ULift.{u+1} Λ) := s
      exact congrArg (fun a => t a)
        (congrArg (fun k : above q V.unop ⟶ above p U.unop => k z)
          (restrictionAbove_naturality p q i h f.unop)) }

/-- 補題D.1 の `restriction` を任意の近傍で計算するための前合成表示。 -/
theorem restriction_app (U : B.Etale) :
    (restriction p q Λ i h).val.app (op U) =
      ModuleCat.ofHom (LocallyConstant.comapₗ Λ
        ⟨restrictionAbove p q i h U, (restrictionAbove p q i h U).continuous⟩) := rfl

/-- 補題D.1 の部分族への制限の恒等則。同じ族への恒等射は切断を保つ。 -/
theorem restriction_id :
    restriction p p Λ (𝟙 Z) (Category.id_comp p) = 𝟙 (direct p Λ) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
  let t : LocallyConstant (above p U.unop) (ULift.{u+1} Λ) := s
  exact congrArg (fun k : above p U.unop ⟶ above p U.unop => t (k z))
    (restrictionAbove_id p U.unop)

/-- 補題D.1 の部分族への制限の合成則。基底上の射の合成に対して反変となる。 -/
theorem restriction_comp (r : W ⟶ B) (j : W ⟶ Y) (k : j ≫ q = r) :
    restriction p q Λ i h ≫ restriction q r Λ j k =
      restriction p r Λ (j ≫ i) (by rw [Category.assoc, h, k]) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
  let t : LocallyConstant (above p U.unop) (ULift.{u+1} Λ) := s
  exact congrArg (fun a : above r U.unop ⟶ above p U.unop => t (a z))
    (restrictionAbove_comp p q i h r j k U.unop)

variable {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)

/-- 補題D.1 の基底上の射から誘導される幾何ファイバーの射。
部分族では値の包含を表す射であり、mathlib の `pullback.map` による。 -/
abbrev restrictionFiber : pullback x q ⟶ pullback x p :=
  pullback.map x q x p (𝟙 _) i (𝟙 _) (by simp) (by rw [Category.comp_id, h])

/-- 補題D.1 の `fiberTo` と部分族の制限の可換性。
基底上の条件 `h` だけで幾何ファイバーと各近傍での二つの射が両立する。 -/
theorem fiberTo_restrictionAbove {U : B.Etale} (y : (lifts x).obj U) :
    fiberTo x q y ≫ restrictionAbove p q i h U = restrictionFiber p q i h x ≫ fiberTo x p y := by
  apply (change_isPullback p U).hom_ext
  · rw [Category.assoc, restrictionAbove_fst, fiberTo_fst, Category.assoc, fiberTo_fst,
      ← Category.assoc, pullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, restrictionAbove_snd, ← Category.assoc, fiberTo_snd,
      Category.assoc, fiberTo_snd, pullback.lift_snd]

/-- 補題D.1 の茎における部分族への制限。幾何点で評価すると、誘導された
ファイバーの射による前合成と一致する。分離閉性は `point` の構成に用いる。 -/
theorem restriction_readFiber [IsSepClosed Ω] :
    (point x).presheafFiber.map (restriction p q Λ i h).val ≫ readFiber x q Λ =
      readFiber x p Λ ≫ ModuleCat.ofHom (LocallyConstant.comapₗ Λ
        ⟨restrictionFiber p q i h x, (restrictionFiber p q i h x).continuous⟩) := by
  apply (point x).presheafFiber_hom_ext
  intro U y
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc]
  change (restriction p q Λ i h).val.app (op U) ≫ germ x (direct q Λ).val U y ≫
    readFiber x q Λ = germ x (direct p Λ).val U y ≫ readFiber x p Λ ≫ _
  rw [germ_readFiber, ← Category.assoc _ (readFiber x p Λ), germ_readFiber]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
  let t : LocallyConstant (above p U) (ULift.{u+1} Λ) := s
  exact congrArg (fun k : pullback x q ⟶ above p U => t (k z))
    (fiberTo_restrictionAbove p q i h x y)

end SHIGURE.SmallEtale
