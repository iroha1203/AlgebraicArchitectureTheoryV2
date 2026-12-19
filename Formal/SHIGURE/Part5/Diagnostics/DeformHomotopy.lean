import Formal.SHIGURE.Part5.Diagnostics.DeformDual
import Mathlib.Algebra.Homology.Homotopy

/-!
# 定理16.22　双対コチェインのホモトピー同値

## Implementation notes

式(16.22a)の符号を保ち、恒等射から `s^*` と `r^*` の合成へのホモトピーを作る。
定義16.1 の零延長では次数対 (1, 0)、(2, 1) だけが非零になり得る。
三次数ごとに商を比較すると、有限合成に使うホモトピーの情報を失うため、
整数次数の `HomotopyEquiv` を構成してから全次数に `toHomologyIso` を適用する。
`simps` の生成補題は同値と同型の順射・逆射を元の双対射と誘導射に戻す向きにだけ簡約し、定義全体の展開を避ける。
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation

variable {K L : Cells.{u}} {Λ : Type w} [CommRing Λ] (d : Strong K L Λ)

/-- 定理16.22 の次数を一つ上げる `h` を双対化した `Strong.pullHomotopy` の成分。 -/
private def Strong.dualStep : ∀ i j : ℤ, (L.cochains Λ).X i ⟶ (L.cochains Λ).X j
  | 1, 0 => ModuleCat.ofHom (Cells.pull d.h₀)
  | 2, 1 => ModuleCat.ofHom (Cells.pull d.h₁)
  | _, _ => 0

/-- 定理16.22 の式(16.22a)の第二式から得る、定義16.1 の複体上のホモトピー。 -/
def Strong.pullHomotopy : Homotopy (𝟙 (L.cochains Λ)) (d.s.pull ≫ d.r.pull) where
  hom := d.dualStep
  zero i j hij := by
    unfold dualStep
    split
    · exact (hij rfl).elim
    · exact (hij rfl).elim
    · rfl
  comm i := by
    by_cases h₀ : i = 0
    · subst i
      have e : d.dualStep 0 (-1) = 0 := rfl
      rw [← sub_eq_iff_eq_add, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl), e, zero_comp, add_zero,
        Cells.cochains_d_zero]
      exact ModuleCat.hom_ext d.pull_hom₀
    by_cases h₁ : i = 1
    · subst i
      rw [← sub_eq_iff_eq_add, dNext_eq _ (show (ComplexShape.up ℤ).Rel 1 2 from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
        Cells.cochains_d_zero, Cells.cochains_d_one]
      exact ModuleCat.hom_ext d.pull_hom₁
    by_cases h₂ : i = 2
    · subst i
      have e : d.dualStep 3 2 = 0 := rfl
      rw [← sub_eq_iff_eq_add, dNext_eq _ (show (ComplexShape.up ℤ).Rel 2 3 from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel 1 2 from rfl), e, comp_zero, zero_add,
        Cells.cochains_d_one]
      exact ModuleCat.hom_ext d.pull_hom₂
    exact (Three.isZero_X (L.short Λ) i h₀ h₁ h₂).eq_of_src _ _

/-- 定理16.22 の式(16.22a)で与えた頂点から辺への写像が双対ホモトピーの一次を決める。 -/
theorem Strong.pullHomotopy_one :
    d.pullHomotopy.hom 1 0 = ModuleCat.ofHom (Cells.pull d.h₀) := rfl

/-- 定理16.22 の式(16.22a)で与えた辺から面への写像が双対ホモトピーの二次を決める。 -/
theorem Strong.pullHomotopy_two :
    d.pullHomotopy.hom 2 1 = ModuleCat.ofHom (Cells.pull d.h₁) := rfl

/-- 定理16.22 の式(16.22a)の両式から、双対の二つの射がホモトピー逆となる。 -/
@[simps hom inv]
def Strong.pullEquiv : HomotopyEquiv (K.cochains Λ) (L.cochains Λ) where
  hom := d.r.pull
  inv := d.s.pull
  homotopyHomInvId := Homotopy.ofEq d.pull_rs
  homotopyInvHomId := d.pullHomotopy.symm

/-- 定理16.22 の全次数での不変性。本文の任意の可換環上で式(16.22a)から得た
`Strong.pullEquiv` により、各次数のコホモロジー上で `r^*` と `s^*` は互いに逆となる。 -/
@[simps! hom inv]
def Strong.cohomologyIso (i : ℤ) :
    (K.cochains Λ).homology i ≅ (L.cochains Λ).homology i :=
  d.pullEquiv.toHomologyIso i

end SHIGURE.Diagnostic.Deformation
