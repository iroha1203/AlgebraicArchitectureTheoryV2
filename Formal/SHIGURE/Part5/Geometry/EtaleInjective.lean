import Formal.SHIGURE.Part5.Geometry.EtaleFiber
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-!
# 補題D.1　幾何ファイバー上の値による芽の一致判定

## Implementation notes

二つの芽を余極限の同じ段階で表し、切断が異なる点の集合を近傍へ射影する。
普遍閉性によりその像は閉じているので、補集合への細分で一致を示せる。
この方向には有限代数の冪等元の表示を選ぶ必要がなく、一般の普遍閉射に適用できる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
universe u

namespace SHIGURE.SmallEtale

variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)
variable {Z : Scheme.{u}} (p : Z ⟶ B) (Λ : Type u) [Ring Λ]

/-- 補題D.1 の `fiberTo` の補助補題。指定した点を通る近傍の上での
幾何ファイバーを、引き戻しの貼り合わせによって同定する。 -/
theorem fiberTo_isPullback {U : B.Etale} (y : (lifts x).obj U) :
    IsPullback (pullback.fst x p) (fiberTo x p y) (arrow x y) (changeFst p U) := by
  refine IsPullback.of_bot ?_ (fiberTo_fst x p y).symm (change_isPullback p U)
  rw [fiberTo_snd, arrow_comp]
  exact IsPullback.of_hasPullback x p

/-- 補題D.1 の近傍を指定した開集合へ細分する。
幾何点の像が含まれるという条件により開埋め込みへの持ち上げが得られる。 -/
private theorem refine_open {U : B.Etale} (y : (lifts x).obj U) (D : (overBase U).left.Opens)
    (h : Set.range (arrow x y) ⊆ D) :
    ∃ (V : B.Etale) (f : V ⟶ U) (z : (lifts x).obj V), (lifts x).map f z = y ∧
      ∀ v : (overBase V).left, ((Scheme.Etale.forget B).map f).left v ∈ D := by
  have hr : Set.range (arrow x y) ⊆ Set.range D.ι := by rwa [D.range_ι]
  letI : Etale (overBase U).hom := U.prop
  let V : B.Etale := MorphismProperty.Over.mk ⊤ (D.ι ≫ (overBase U).hom)
    (inferInstanceAs (Etale (D.ι ≫ (overBase U).hom)))
  let f : V ⟶ U := MorphismProperty.Over.homMk D.ι rfl
  let z := liftTo x V (IsOpenImmersion.lift D.ι (arrow x y) hr) (by
    change _ ≫ D.ι ≫ (overBase U).hom = x
    rw [← Category.assoc, IsOpenImmersion.lift_fac, arrow_comp])
  refine ⟨V, f, z, ?_, fun v => v.2⟩
  apply ULift.ext
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

variable [UniversallyClosed p]
attribute [local instance] forget_preservesFilteredColimits

/-- 補題D.1 の一致判定の補助補題。本文の有限射から従う普遍閉性で
不一致集合の像を閉じ、幾何ファイバー上の一致を近傍上の一致に延長する。 -/
private theorem exists_refinement_eq {U : B.Etale} (y : (lifts x).obj U)
    (s t : LocallyConstant (above p U) (ULift.{u+1} Λ))
    (h : ∀ q : ↥(pullback x p), s (fiberTo x p y q) = t (fiberTo x p y q)) :
    ∃ (V : B.Etale) (f : V ⟶ U) (z : (lifts x).obj V), (lifts x).map f z = y ∧
      (direct p Λ).val.map f.op s = (direct p Λ).val.map f.op t := by
  let S := {w : above p U | s w = t w}ᶜ
  have hS : IsClosed S := IsOpen.isClosed_compl
    ((s.isLocallyConstant.prodMk t.isLocallyConstant) {a | a.1 = a.2})
  letI : UniversallyClosed (changeFst p U) :=
    MorphismProperty.of_isPullback (P := @UniversallyClosed) (change_isPullback p U).flip
      inferInstance
  let D : (overBase U).left.Opens :=
    ⟨(changeFst p U '' S)ᶜ, ((changeFst p U).isClosedMap S hS).isOpen_compl⟩
  have hr : Set.range (arrow x y) ⊆ D := by
    rintro _ ⟨v, rfl⟩ ⟨w, hw, he⟩
    obtain ⟨q, _, hq⟩ := Scheme.exists_preimage_of_isPullback (fiberTo_isPullback x p y) v w he.symm
    exact hw (hq ▸ h q)
  obtain ⟨V, f, z, hz, hD⟩ := refine_open x y D hr
  refine ⟨V, f, z, hz, LocallyConstant.ext fun v => ?_⟩
  let g := ((Scheme.Etale.forget Z).map ((change p).map f)).left
  change s (g v) = t (g v)
  by_contra hn
  apply hD (changeFst p V v)
  refine ⟨g v, hn, ?_⟩
  exact congrArg (fun k : above p V ⟶ (overBase U).left => k v) (change_map_isPullback p f).w.symm

/-- 補題D.1 の茎同型の単射性。本文の有限射の普遍閉性と、幾何点の体の
分離閉性を使う。診断係数は任意の環でよい。 -/
theorem readFiber_injective [IsSepClosed Ω] : Function.Injective (readFiber x p Λ) := by
  intro a b h
  obtain ⟨U, y, s, t, rfl, rfl⟩ :=
    (point x).toPresheafFiber_jointly_surjective₂ (P := (direct p Λ).val) a b
  change readFiber x p Λ (germ x (direct p Λ).val U y s) =
    readFiber x p Λ (germ x (direct p Λ).val U y t) at h
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, germ_readFiber] at h
  apply ((point x).toPresheafFiber_eq_iff' (P := (direct p Λ).val) U y s t).mpr
  apply exists_refinement_eq x p Λ y s t
  exact fun q => congrArg (fun r : LocallyConstant ↥(pullback x p) (ULift.{u+1} Λ) => r q) h

end SHIGURE.SmallEtale
