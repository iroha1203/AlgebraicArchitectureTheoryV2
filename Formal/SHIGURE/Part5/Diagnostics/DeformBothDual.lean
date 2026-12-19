import Formal.SHIGURE.Part5.Diagnostics.DeformTripDual
import Mathlib.Algebra.Homology.Homotopy

/-!
# 定理16.22　逆変形を含む有限列の双対ホモトピー同値

## Implementation notes

列の両端で式(16.22a)を双対化する。一方の往復を恒等射とする構成では、
展開と縮約が混じる列を扱えない。そこで各端点の `RoundTrip` に同じ構成を使う。
式の符号に合わせて恒等射から往復へのホモトピーを作り、mathlib の
`HomotopyEquiv` に渡すときに向きを反転する。`simps` は同値の各射を元の鎖写像の
双対へ、往復のホモトピーを各端点の双対ホモトピーの逆向きへ簡約する。
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u r
noncomputable section
namespace SHIGURE.Diagnostic.Deformation

variable {K L : Cells.{u}} {Λ : Type r} [CommRing Λ]
  {a : Chain K L Λ} {b : Chain L K Λ} (d : RoundTrip a b)

/-- 定理16.22 の往復の式に現れる二つの成分の双対を、定義16.1 に従って零延長する。 -/
private def RoundTrip.dualStep : ∀ i j : ℤ, (K.cochains Λ).X i ⟶ (K.cochains Λ).X j
  | 1, 0 => ModuleCat.ofHom (Cells.pull d.h₀)
  | 2, 1 => ModuleCat.ofHom (Cells.pull d.h₁)
  | _, _ => 0

/-- 定理16.22 の任意の可換係数環上で、式(16.22a)の合成から得た往復を
定義16.1 のコチェイン複体に移す。双対化により鎖写像の合成順が反転する。 -/
def RoundTrip.pullHomotopy : Homotopy (𝟙 (K.cochains Λ)) (b.pull ≫ a.pull) where
  hom := d.dualStep
  zero i j hij := by
    unfold dualStep
    split
    · exact (hij rfl).elim
    · exact (hij rfl).elim
    · rfl
  comm i := by
    rw [← sub_eq_iff_eq_add]
    by_cases h₀ : i = 0
    · subst i
      have e : d.dualStep 0 (-1) = 0 := rfl
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl), e, zero_comp, add_zero,
        Cells.cochains_d_zero]
      exact ModuleCat.hom_ext d.pull_hom₀
    by_cases h₁ : i = 1
    · subst i
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 1 2 from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
        Cells.cochains_d_zero, Cells.cochains_d_one]
      exact ModuleCat.hom_ext d.pull_hom₁
    by_cases h₂ : i = 2
    · subst i
      have e : d.dualStep 3 2 = 0 := rfl
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 2 3 from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel 1 2 from rfl), e, comp_zero, zero_add,
        Cells.cochains_d_one]
      exact ModuleCat.hom_ext d.pull_hom₂
    exact (Three.isZero_X (K.short Λ) i h₀ h₁ h₂).eq_of_src _ _

/-- 定理16.22 の頂点でのホモトピーから `RoundTrip.pullHomotopy` の一次を読む API。 -/
theorem RoundTrip.pullHomotopy_one :
    d.pullHomotopy.hom 1 0 = ModuleCat.ofHom (Cells.pull d.h₀) := rfl

/-- 定理16.22 の辺でのホモトピーから `RoundTrip.pullHomotopy` の二次を読む API。 -/
theorem RoundTrip.pullHomotopy_two :
    d.pullHomotopy.hom 2 1 = ModuleCat.ofHom (Cells.pull d.h₁) := rfl

/-- 定理16.22 の有限合成に対する双対ホモトピー同値。本文の可換係数環上で
`Strong.both` とその逆向きを合成して得る両端の往復から、二つの逆法則を導く。 -/
@[simps hom inv homotopyHomInvId homotopyInvHomId]
def Both.pullEquiv (d : Both K L Λ) : HomotopyEquiv (K.cochains Λ) (L.cochains Λ) where
  hom := d.inv.pull
  inv := d.hom.pull
  homotopyHomInvId := d.left.pullHomotopy.symm
  homotopyInvHomId := d.right.pullHomotopy.symm

end SHIGURE.Diagnostic.Deformation
