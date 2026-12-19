import Formal.SHIGURE.Part5.Operations.PrimitiveRead

/-!
# 構成16.12　関係の連結成分による実際の操作の自由基底

## Implementation notes

原始関係 `R` の有限ジグザグによる成分を `Quot R` で表す。関係の両端で
`step` が一致するため、代表を選ばず `Quot.lift` で逆写像を定められる。
発生ラベルを基底にすると定理16.13 の関係完全性が必要になるので、ここでは
構成16.12 の商群を任意の `R` について扱う。有限台表示により有限性も不要である。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Operation

variable {S L : Type u} (R : L × S → L × S → Prop)

/-- 構成16.12 の商群からの線形写像の外延性。原始操作での一致から、
商射の全射性と自由加群の生成性によって全体での一致を得る。 -/
theorem moves_ext {A : Type*} [AddCommGroup A] [Module ℤ A] {f g : Moves R →ₗ[ℤ] A}
    (h : ∀ p, f (step R p) = g (step R p)) : f = g := by
  apply (LinearMap.cancel_right (differences R).mkQ_surjective).mp
  exact Finsupp.lhom_ext' fun p => LinearMap.ext_ring (h p)

/-- 構成16.12 の成分基底同型。原始関係だけから、商群と成分ごとの整数の直和を同定する。 -/
def componentEquiv : Moves R ≃ₗ[ℤ] (Quot R →₀ ℤ) := by
  let f := extend R (fun p => single (Quot.mk R p) (1 : ℤ))
    (fun _ _ h => congrArg (fun c => single c 1) (Quot.sound h))
  let g := linearCombination ℤ (Quot.lift (step R) (fun _ _ h => step_eq R h))
  have hf (p) : f (step R p) = single (Quot.mk R p) 1 := extend_step R _ _ p
  have hg (p) : g (single (Quot.mk R p) 1) = step R p := by
    simp only [g, linearCombination_single, one_smul]
  refine LinearEquiv.ofLinear f g ?_ ?_
  · refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    refine Quot.inductionOn c fun p => ?_
    change f (g (single (Quot.mk R p) 1)) = single (Quot.mk R p) 1
    rw [hg, hf]
  · refine moves_ext R fun p => ?_
    change g (f (step R p)) = step R p
    rw [hf, hg]

/-- 構成16.12 の `componentEquiv` の計算式。原始操作をその成分の単位ベクトルへ送る。 -/
theorem componentEquiv_step (p : L × S) :
    componentEquiv R (step R p) = single (Quot.mk R p) 1 := by
  rw [componentEquiv, LinearEquiv.ofLinear_apply, extend_step]

/-- 構成16.12 の `componentEquiv` の逆の計算式。各成分の任意の代表を使える。 -/
theorem componentEquiv_symm_single (p : L × S) :
    (componentEquiv R).symm (single (Quot.mk R p) 1) = step R p := by
  rw [← componentEquiv_step, LinearEquiv.symm_apply_apply]

end SHIGURE.Diagnostic.Operation
