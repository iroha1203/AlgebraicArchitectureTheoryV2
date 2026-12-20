import Formal.SHIGURE.Part2.Families.AffineRealizations
import Formal.SHIGURE.Part2.Descent.ExpressionNaturality
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Projective

/-!
# 構成16.8　有限局所自由な実現族上のトレース

## Implementation notes

第6章のアフィン実現では、各担体は有限射影加群であり、大域基底があるとは限らない。
有限基底が存在しない場合に 0 を返す `LinearMap.trace` の代わりに、有限自由加群の
直和因子として自己準同型を零で延長し、`Matrix.trace` を取る。長方形行列の積の
トレースを用いて補加群と基底の選択を消す。原始操作の有限式には第2部の
`TensorExpression` を使い、実現の同型による式の輸送も同じ評価から得る。
-/

open CategoryTheory SHIGURE.CoefficientDescent SHIGURE.RealizationFamilies

noncomputable section
universe u
namespace SHIGURE.Diagnostic.Scalar

variable {A M N : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N]

/-- 構成16.8 の分裂を得る補題。第6章の有限局所自由性から有限射影性を得る。 -/
theorem exists_free_split (h : FiniteLocallyFree A M) :
    ∃ (n : ℕ) (p : (Fin n → A) →ₗ[A] M) (i : M →ₗ[A] Fin n → A), p ∘ₗ i = LinearMap.id := by
  obtain ⟨hf, hp⟩ := finiteLocallyFree_iff_finite_projective.mp h
  obtain ⟨n, p, i, _, _, hi⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  exact ⟨n, p, i, hi⟩

/-- 構成16.8 のトレースを計算できる分裂の存在。自由加群の階数は 0 でもよい。 -/
private theorem exists_split_trace (h : FiniteLocallyFree A M) (T : Module.End A M) :
    ∃ a : A, ∃ (n : ℕ) (p : (Fin n → A) →ₗ[A] M) (i : M →ₗ[A] Fin n → A),
      p ∘ₗ i = LinearMap.id ∧
        a = (LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
          (i ∘ₗ T ∘ₗ p)).trace := by
  obtain ⟨n, p, i, hi⟩ := exists_free_split h
  exact ⟨_, n, p, i, hi, rfl⟩

/-- 構成16.8 の有限局所自由な担体上のトレース。分裂は有限局所自由性から選ぶ。 -/
def projectiveTrace (h : FiniteLocallyFree A M) (T : Module.End A M) : A :=
  (exists_split_trace h T).choose

/-- 構成16.8 のトレースは任意の有限自由加群への分裂で計算できる。
仮定は分裂の等式と補助加群の有限基底だけで、二つの基底の濃度は異なってよい。 -/
theorem projectiveTrace_eq_split (h : FiniteLocallyFree A M) (T : Module.End A M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A N)
    (p : N →ₗ[A] M) (i : M →ₗ[A] N) (hi : p ∘ₗ i = LinearMap.id) :
    projectiveTrace h T = (LinearMap.toMatrix b b (i ∘ₗ T ∘ₗ p)).trace := by
  obtain ⟨n, q, j, hj, ht⟩ := (exists_split_trace h T).choose_spec
  let c := Pi.basisFun A (Fin n)
  have eq := Matrix.trace_mul_comm (LinearMap.toMatrix b c (j ∘ₗ T ∘ₗ p))
    (LinearMap.toMatrix c b (i ∘ₗ q))
  rw [← LinearMap.toMatrix_comp c b c, ← LinearMap.toMatrix_comp b c b] at eq
  have h₁ : (j ∘ₗ T ∘ₗ p) ∘ₗ (i ∘ₗ q) = j ∘ₗ T ∘ₗ q := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun y => j (T y)) (LinearMap.congr_fun hi (q x))
  have h₂ : (i ∘ₗ q) ∘ₗ (j ∘ₗ T ∘ₗ p) = i ∘ₗ T ∘ₗ p := by
    apply LinearMap.ext
    intro x
    exact congrArg i (LinearMap.congr_fun hj (T (p x)))
  rw [h₁, h₂] at eq
  exact ht.trans eq

/-- 構成16.8 の自由チャートでの計算規則。名前付き基底を含む任意の有限基底を使える。 -/
theorem projectiveTrace_eq_matrix (h : FiniteLocallyFree A M) (T : Module.End A M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A M) :
    projectiveTrace h T = (LinearMap.toMatrix b b T).trace := by
  simpa only [LinearMap.comp_id, LinearMap.id_comp] using
    projectiveTrace_eq_split h T b LinearMap.id LinearMap.id rfl

/-- 構成16.8 の基底変更公式。チャートの基底変更行列は単元である。 -/
theorem projectiveTrace_eq_conj_matrix (h : FiniteLocallyFree A M) (T : Module.End A M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A M)
    (P : (Matrix ι ι A)ˣ) :
    projectiveTrace h T =
      ((↑P⁻¹ : Matrix ι ι A) * LinearMap.toMatrix b b T * (P : Matrix ι ι A)).trace :=
  (projectiveTrace_eq_matrix h T b).trans (Matrix.trace_units_conj' P _).symm

/-- 構成16.8 の基底変更不変性を、有限局所自由加群の間の互いに逆な写像に拡張する。
自己準同型の可換図式は実現の同型と原始式の自然性から得る。 -/
theorem projectiveTrace_eq_of_iso (h : FiniteLocallyFree A M) (h' : FiniteLocallyFree A N)
    (T : Module.End A M) (U : Module.End A N) (f : M →ₗ[A] N) (g : N →ₗ[A] M)
    (hg : g ∘ₗ f = LinearMap.id) (hf : f ∘ₗ g = LinearMap.id) (e : f ∘ₗ T = U ∘ₗ f) :
    projectiveTrace h T = projectiveTrace h' U := by
  obtain ⟨n, p, i, hi⟩ := exists_free_split h
  let b := Pi.basisFun A (Fin n)
  have split : (f ∘ₗ p) ∘ₗ (i ∘ₗ g) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact (congrArg f (LinearMap.congr_fun hi (g x))).trans (LinearMap.congr_fun hf x)
  rw [projectiveTrace_eq_split h T b p i hi,
    projectiveTrace_eq_split h' U b (f ∘ₗ p) (i ∘ₗ g) split]
  have eq : (i ∘ₗ g) ∘ₗ U ∘ₗ (f ∘ₗ p) = i ∘ₗ T ∘ₗ p := by
    apply LinearMap.ext
    intro x
    exact congrArg i ((congrArg g (LinearMap.congr_fun e (p x)).symm).trans
      (LinearMap.congr_fun hg (T (p x))))
  rw [eq]

variable {k : Type u} [CommRing k] {sig : Signature.{u}} {P : AffineLawPresentation k sig}
    {rank : sig.SortType → ℕ} {c : k →+* A} {s : sig.SortType}

/-- 構成16.8 の正則スカラー読み出し。第6章のアフィン実現の担体で、指定した
原始操作の有限式を実現係数環に移してから評価する。 -/
def affineTrace (D : AffineRealization P rank c)
    (t : TensorExpression k sig (.sort s) (.sort s)) : A :=
  projectiveTrace (D.property.1 s) ((t.mapScalars c).eval D.obj)

/-- 構成16.8 の読み出しは第6章の実現の同型で保存される。
両方向の写像と演算との可換性はこの同型のデータから得る。 -/
theorem affineTrace_iso {D E : AffineRealization P rank c} (e : D ≅ E)
    (t : TensorExpression k sig (.sort s) (.sort s)) : affineTrace D t = affineTrace E t :=
  projectiveTrace_eq_of_iso (D.property.1 s) (E.property.1 s)
    ((t.mapScalars c).eval D.obj) ((t.mapScalars c).eval E.obj)
    (e.hom.hom.onSort s) (e.inv.hom.onSort s)
    (congrArg (fun f : D ⟶ D => f.hom.onSort s) e.hom_inv_id)
    (congrArg (fun f : E ⟶ E => f.hom.onSort s) e.inv_hom_id)
    ((t.mapScalars c).eval_natural e.hom.hom)

end SHIGURE.Diagnostic.Scalar
