import Formal.SHIGURE.Part5.Numbering.NumberRadical
import Formal.SHIGURE.Part5.Numbering.NumberTransition
import Formal.SHIGURE.Part5.Numbering.SwapAction

/-!
# 例D.10・定理16.32　二根の局所系の交換作用

## Implementation notes

幾何基点での根の列挙と二座標への同定を独立に選ぶ。指定成分から来る同じ群要素によって
任意の診断係数で交換を得るため、係数を選ぶ前にモノドロミーの元を取る。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

open Polynomial CommRingCat
variable (k : Type u) [Field k]
variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of (LaurentPolynomial k)))
local notation "q₂" => FiniteRoot.projection (radical (parameter k))

open SHIGURE.Diagnostic.Swap

/-- 例D.10 の幾何の標数条件で平方根の被覆のモノドロミーに交換がある。
命題D.9 の局所系の遷移は二座標の関数に移すと `exchange` になる。
有限 étale 性は二次式と単元である座標から、二つの列挙は `nonempty_radical_order`
から得られる。診断係数には標数条件を課さない。 -/
theorem permute_radical (h2 : (2 : k) ≠ 0) (n : ℕ) (e : Fin n ≃ Fiber x q₂)
    (d : Bool ≃ Fiber x q₂) :
    letI := (radical_finite_surjective (parameter k)).1
    letI := etale_radical_parameter k h2
    ∃ γ : group q₂ n x e, ∀ (Λ : Type*) [Ring Λ] (v : Fiber x q₂ → Λ),
      LinearEquiv.funCongrLeft Λ Λ d (permute q₂ n x e Λ γ v) =
        exchange Λ (LinearEquiv.funCongrLeft Λ Λ d v) := by
  letI := (radical_finite_surjective (parameter k)).1
  letI := etale_radical_parameter k h2
  obtain ⟨γ, hγ⟩ := monodromy_radical k x h2 n e d
  refine ⟨γ, ?_⟩
  intro Λ _ v
  funext j
  change permute q₂ n x e Λ γ v (d j) = v (d (!j))
  rw [permute_apply, hγ]

end SHIGURE.Diagnostic.Numbering
