import Formal.SHIGURE.Part5.Geometry.RootCoordinates
import Mathlib.RingTheory.FinitePresentation

/-!
# 補題D.6　有限自由代数の冪等元を表す有限表示代数

## Implementation notes

有限基底の各座標に一つずつ不定元を置き、冪等性の座標方程式で割る。
特定の剰余体の解集合から消去イデアルを取ると、冪零元を含む代数上の解を比較できない。
ここでは任意の係数代数への評価と方程式の可換性を使って、商環の普遍性から解を復元する。
-/

open Module MvPolynomial
noncomputable section
namespace SHIGURE.FiniteRoot

variable {A E ι : Type*} [CommRing A] [CommRing E] [Algebra A E] [Fintype ι]
  (b : Basis ι A E) {B C : Type*} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- 補題D.6 の冪等性の方程式は有限基底を固定した任意の係数変更と可換である。 -/
theorem equations_map (g : B →ₐ[A] C) (x : ι → B) :
    equations b (g ∘ x) = g ∘ equations b x := by
  have h : (coordinates b C).symm (g ∘ x) =
      Algebra.TensorProduct.map g (AlgHom.id A E) ((coordinates b B).symm x) := by
    apply (coordinates b C).injective
    rw [coordinates_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [equations_eq, equations_eq]
  rw [h, ← map_mul, ← map_sub, coordinates_map]

/-- 補題D.6 の有限基底から定まる関係イデアル。冪等性の全座標が生成元になる。 -/
def relations : Ideal (MvPolynomial ι A) :=
  Ideal.span (Set.range (equations b (X : ι → MvPolynomial ι A)))

/-- 補題D.6 の冪等元の解スキームの座標環。有限基底に対して商環の代数構造を使う。 -/
abbrev Parameter := MvPolynomial ι A ⧸ relations b

/-- 補題D.6 の有限基底が変数と関係の両方を添字付けるため、座標環は有限表示となる。 -/
theorem finitePresentation : Algebra.FinitePresentation A (Parameter b) :=
  .quotient (Submodule.fg_span (Set.finite_range _))

/-- 補題D.6 の解の判定。任意の係数代数への準同型が関係イデアルを消す条件を、
各不定元の像が満たす冪等性の方程式に帰着する。 -/
theorem relations_le_ker_iff (g : MvPolynomial ι A →ₐ[A] B) :
    relations b ≤ RingHom.ker g ↔ equations b (g ∘ X) = 0 := by
  rw [equations_map]
  constructor
  · intro h
    funext i
    exact h (Ideal.subset_span (Set.mem_range_self i))
  · intro h
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact congrFun h i

/-- 補題D.6 の有限基底を使った解スキームの普遍性。任意の係数代数への点と
その代数における座標方程式の解との間を、商写像と多項式の評価で往復する。 -/
def parameterEquiv (B : Type*) [CommRing B] [Algebra A B] :
    (Parameter b →ₐ[A] B) ≃ {x : ι → B // equations b x = 0} where
  toFun f := ⟨_, (relations_le_ker_iff b (f.comp (Ideal.Quotient.mkₐ A (relations b)))).mp
    (by
      intro p hp
      change f (Ideal.Quotient.mk (relations b) p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero])⟩
  invFun x := Ideal.Quotient.liftₐ (relations b) (aeval x.val) (by
    have hx : relations b ≤ RingHom.ker (aeval x.val : MvPolynomial ι A →ₐ[A] B) := by
      rw [relations_le_ker_iff]
      simpa only [Function.comp_def, aeval_X] using x.property
    exact fun _ hp => hx hp)
  left_inv f := by
    apply Ideal.Quotient.algHom_ext A
    rw [Ideal.Quotient.liftₐ_comp]
    exact (aeval_unique _).symm
  right_inv x := by
    apply Subtype.ext
    funext i
    exact aeval_X x.val i

/-- 補題D.6 の任意の係数代数上の点から、商環の各変数の像として解の座標を読む。 -/
theorem parameterEquiv_apply (f : Parameter b →ₐ[A] B) (i : ι) :
    (parameterEquiv b B f).val i = f (Ideal.Quotient.mk (relations b) (X i)) :=
  rfl

/-- 補題D.6 の解に対応する準同型は、多項式の任意の代表元を解で評価する。 -/
theorem parameterEquiv_symm_apply (x : {x : ι → B // equations b x = 0})
    (p : MvPolynomial ι A) :
    (parameterEquiv b B).symm x (Ideal.Quotient.mk (relations b) p) = aeval x.val p :=
  rfl

/-- 補題D.6 の解スキームの点を任意の係数準同型で送る操作は、座標ごとの写像に一致する。 -/
theorem parameterEquiv_comp (f : Parameter b →ₐ[A] B) (g : B →ₐ[A] C) :
    (parameterEquiv b C (g.comp f)).val = g ∘ (parameterEquiv b B f).val :=
  rfl

end SHIGURE.FiniteRoot
