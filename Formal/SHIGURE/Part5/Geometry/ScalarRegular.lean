import Formal.SHIGURE.Part2.Marked.ChartRingRepresentation
import Formal.SHIGURE.Part2.Families.SchemeLawLocality

/-!
# 構成16.8　アフィン実現上の有限式からの正則読み出し

## Implementation notes

定義6.1 の有限式を実現の演算で展開する。有限環では各入力での値から形式多項式の
係数を復元できるとは限らないため、単項式係数と入力を代入した成分を区別する。
構成16.8 で成分に必要な指定基底を引数に残し、係数変更ではその基底もテンソルする。
構成6.4 のチャートでは選択列が与える基底を使い、式 (6.2) の商環と比較する。
-/

open Module SHIGURE.TensorRealization SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Marked
open scoped TensorProduct

noncomputable section
universe u
namespace SHIGURE.Diagnostic.Scalar

variable {sig : Signature.{u}} {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
  {P : AffineLawPresentation k sig} {rank : sig.SortType → ℕ}
  {Γ : List sig.SortType} {s : sig.SortType}

section Affine

variable {c : k →+* A} (M : AffineRealization P rank c)
  (b : ∀ r, Basis (Fin (rank r)) A (M.obj.carrier r))
  (t : PolynomialTerm k sig Γ s) (j : Fin (rank s))

/-- 構成16.8 の正則スカラー。定義6.1 の自由チャートで出力と単項式を指定する。 -/
def termCoefficient (m : PolynomialInputCoordinates rank Γ →₀ ℕ) : A :=
  MvPolynomial.coeff m (t.expand c M.obj b j)

/-- 構成16.8 の指定成分。定義6.1 の実現の各入力に切断を与えて式を評価する。 -/
def termComponent (x : ∀ i : TensorPosition Γ, M.obj.carrier i.1) : A :=
  (b s).repr (t.eval c M.obj x) j

/-- 構成16.8 の成分を指定入力の座標から計算する公式。
定義6.1 の有限式の展開と評価の比較を使う。 -/
theorem termComponent_eq_aeval (x : ∀ i : TensorPosition Γ, M.obj.carrier i.1) :
    termComponent M b t j x =
      MvPolynomial.aeval (PolynomialTerm.inputValues M.obj b x) (t.expand c M.obj b j) :=
  (t.eval_expand c M.obj b x j).symm

variable [Algebra A B]

/-- 構成16.8・定理16.9 のスカラーの係数変更。定義6.1 の任意の環射に沿って
実現と指定基底を引き戻すと、各係数は元の係数の像になる。 -/
theorem termCoefficient_baseChange (m : PolynomialInputCoordinates rank Γ →₀ ℕ) :
    algebraMap A B (termCoefficient M b t j m) =
      termCoefficient ((affineBaseChange (S := B) P rank c).obj M)
        (extendedBasis M.obj b) t j m := by
  rw [termCoefficient, ← MvPolynomial.coeff_map, t.expand_baseChange]
  rfl

/-- 構成16.8・定理16.9 の成分の係数変更。指定入力も定義6.1 の環射に沿って移す。 -/
theorem termComponent_baseChange (x : ∀ i : TensorPosition Γ, M.obj.carrier i.1) :
    algebraMap A B (termComponent M b t j x) =
      termComponent ((affineBaseChange (S := B) P rank c).obj M)
        (extendedBasis M.obj b) t j (fun i => (1 : B) ⊗ₜ[A] x i) := by
  change algebraMap A B ((b s).repr (t.eval c M.obj x) j) =
    ((b s).baseChange B).repr
      (t.eval ((algebraMap A B).comp c) (extendStructure A B M.obj)
        (fun i => (1 : B) ⊗ₜ[A] x i)) j
  rw [t.eval_unit, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

end Affine

/-- 構成6.4 の各原始演算を定義6.1 の有限式として読む。変数は演算の各入力に一つずつ取る。 -/
def primitiveTerm (k : Type u) (e : PrimitiveSymbol sig) :
    PolynomialTerm k sig (primitiveArity e).inputs (primitiveArity e).output :=
  match e with
  | .inl f => .total f (fun i => .var i.2)
  | .inr q => .quantity q (fun i => .var i.2)

variable {generators : sig.SortType → ℕ} {I : ChartIndex (sig := sig) generators rank}
  [Algebra k A] (D : NormalizedMarkedFreeRealization (R := A) k I P)

/-- 構成16.8 の指定成分が式 (6.2) の演算係数の像になること。
構成6.4 の選択列による基底で原始演算を評価し、商環の生成元と比較する。 -/
theorem termComponent_primitiveTerm (z : OperationCoordinate sig rank) :
    termComponent (normalizedToAffine P D) D.val.carrierBasis (primitiveTerm k z.1) z.2.1
        (fun i => D.val.carrierBasis i.1 (z.2.2 i)) =
      chartHomOfRealization k I P D (chartGenerator rank I P (.inr z)) := by
  have h := congrFun (assignmentOfChartHom_chartHomOfRealization k I P D) (.inr z)
  obtain ⟨e, j, idx⟩ := z
  cases e <;> exact h.symm

/-- 構成6.4 の選択基底での展開の比較に使う補題。演算係数の比較は
下の特殊化定理で式 (6.2) のチャートの表現性から与える。 -/
private theorem expand_map_of_coordinates [Algebra k B]
    (U : NormalizedMarkedFreeRealization (R := B) k I P) (f : B →ₐ[k] A)
    (h : ∀ z, f (U.val.coordinates I (.inr z)) = D.val.coordinates I (.inr z))
    (t : PolynomialTerm k sig Γ s) :
    ∀ j, MvPolynomial.map f.toRingHom
        (t.expand (algebraMap k B) U.val.realization U.val.carrierBasis j) =
      t.expand (algebraMap k A) D.val.realization D.val.carrierBasis j := by
  classical
  induction t with
  | var i => intro j; exact MvPolynomial.map_X _ _
  | total op args ih =>
    intro j
    simp only [PolynomialTerm.expand, operationPolynomial, map_sum, map_mul,
      MvPolynomial.map_C, map_prod]
    apply Finset.sum_congr rfl
    intro idx _
    congr 1
    · exact congrArg MvPolynomial.C (h ⟨.inl op, j, idx⟩)
    · exact Finset.prod_congr rfl (fun i _ => ih i (idx i))
  | quantity op args ih =>
    intro j
    simp only [PolynomialTerm.expand, operationPolynomial, map_sum, map_mul,
      MvPolynomial.map_C, map_prod]
    apply Finset.sum_congr rfl
    intro idx _
    congr 1
    · exact congrArg MvPolynomial.C (h ⟨.inr op, j, idx⟩)
    · exact Finset.prod_congr rfl (fun i _ => ih i (idx i))
  | zero s => intro j; exact map_zero _
  | add a b ha hb =>
    intro j
    simp only [PolynomialTerm.expand, map_add, ha j, hb j]
  | smul a b hb =>
    intro j
    simp only [PolynomialTerm.expand, map_mul, MvPolynomial.map_C, hb j]
    exact congrArg (fun v => MvPolynomial.C v * _) (f.commutes a)

/-- 構成16.8 の多項式係数の正則性。構成6.4 の商環上の普遍実現で読んだ
単項式係数が、任意の正規化された実現での係数を与える。環射と基底は
チャートの表現性と選択列から得る。 -/
theorem chartHomOfRealization_termCoefficient (t : PolynomialTerm k sig Γ s)
    (j : Fin (rank s)) (m : PolynomialInputCoordinates rank Γ →₀ ℕ) :
    let U := realizationOfChartHom k I P (AlgHom.id k (ChartRing rank I P))
    chartHomOfRealization k I P D
        (termCoefficient (normalizedToAffine P U) U.val.carrierBasis t j m) =
      termCoefficient (normalizedToAffine P D) D.val.carrierBasis t j m := by
  intro U
  let f := chartHomOfRealization k I P D
  have hu : U.val.coordinates I = chartGenerator rank I P :=
    coordinates_dataOfAssignment k I (assignmentOfChartHom k I P (AlgHom.id k _))
  have h (z : OperationCoordinate sig rank) :
      f (U.val.coordinates I (.inr z)) = D.val.coordinates I (.inr z) := by
    rw [hu]
    exact congrFun (assignmentOfChartHom_chartHomOfRealization k I P D) (.inr z)
  change f.toRingHom (MvPolynomial.coeff m
    (t.expand (algebraMap k _) U.val.realization U.val.carrierBasis j)) = _
  rw [← MvPolynomial.coeff_map, expand_map_of_coordinates D U f h t j]
  rfl

end SHIGURE.Diagnostic.Scalar
