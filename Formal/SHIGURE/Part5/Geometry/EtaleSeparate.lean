import Formal.SHIGURE.Part5.Geometry.EtaleFiber

/-!
# 補題D.1・D.6　幾何ファイバーの一点を切り出す開閉集合と評価の全射性

## Implementation notes

点ごとに異なる étale 近傍を使えるよう、指示関数に値を掛けた切断を各近傍で作り、
芽に移してから有限和を取る。これにより近傍上の開閉集合が互いに素であることや、
一つの近傍を覆うことを要求せずに済む。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.SmallEtale

variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)
  {Z : Scheme.{u}} (p : Z ⟶ B) (Λ : Type u) [Ring Λ] [IsSepClosed Ω]

/-- 補題D.1・D.6 の開閉集合上で一定値を取る切断の評価。
任意の近傍上の開閉集合を幾何ファイバーに引き戻すと、その上の指示関数になる。 -/
theorem readFiber_indicator {U : B.Etale} (y : (lifts x).obj U)
    {s : Set (above p U)} (hs : IsClopen s) (c : ULift.{u+1} Λ) (b : ↥(pullback x p)) :
    readFiber x p Λ (germ x (direct p Λ).val U y
      ((LocallyConstant.const (above p U) c).indicator hs)) b =
      Set.indicator (fiberTo x p y ⁻¹' s) (fun _ => c) b := by
  rw [← ModuleCat.comp_apply, germ_readFiber]
  exact (Set.indicator_comp_right (fiberTo x p y) (s := s) (g := fun _ => c) (x := b)).symm

/-- 補題D.1・D.6 の茎の全射性を示すための補題。有限ファイバーの各点が近傍上の
開閉集合で切り出せるとき、各点の値を指定した芽の和で任意の切断を持ち上げられる。
開閉集合の存在は本文の冪等元の降下で示すべき条件である。 -/
theorem readFiber_surjective_of_singletons [Finite ↥(pullback x p)]
    (h : ∀ a : ↥(pullback x p), ∃ (U : B.Etale) (y : (lifts x).obj U) (s : Set (above p U)),
      IsClopen s ∧ fiberTo x p y ⁻¹' s = {a}) :
    Function.Surjective (readFiber x p Λ) := by
  classical
  letI := Fintype.ofFinite ↥(pullback x p)
  intro f
  choose U y s hs he using h
  let t (a : ↥(pullback x p)) := germ x (direct p Λ).val (U a) (y a)
    ((LocallyConstant.const (above p (U a)) (f a)).indicator (hs a))
  refine ⟨∑ a, t a, ?_⟩
  rw [map_sum]
  apply LocallyConstant.ext
  intro b
  change LocallyConstant.evalₗ Λ b (∑ a, readFiber x p Λ (t a)) = f b
  have ht (a : ↥(pullback x p)) :
      LocallyConstant.evalₗ Λ b (readFiber x p Λ (t a)) =
        Set.indicator {a} (fun _ => f a) b := by
    rw [← he a]
    exact readFiber_indicator x p Λ (y a) (hs a) (f a) b
  rw [map_sum]
  simp [ht, Set.indicator]

end SHIGURE.SmallEtale
