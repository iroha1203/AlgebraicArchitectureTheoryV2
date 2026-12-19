import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramCoefficientTransport

/-!
# 構成14.10c　有限自由テンソル記録の座標条件

## Implementation notes

定義8.5の候補の全座標を保ち、各原始操作・量で許されない単項式の係数に
一次方程式を追加する。全入力の総次数だけを指定すると同一 sort の二入力の
一方を二回使う単項式も残るため、型付きの入力位置ごとに次数を検査する。
零項演算では入力位置がなく、定数項を自由に選べる。有限性は元の係数添字から従う。
-/

open SHIGURE.PolynomialRealizations SHIGURE.SemanticChanges.CompletionCandidates
open MvPolynomial

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Tensor

/-- 構成14.10c の多重線形単項式では、各入力位置のスカラー座標をちょうど一度使う。 -/
def OnePerInput {ι : Type u} {r : ι → ℕ} (ν : (Σ i, Fin (r i)) →₀ ℕ) : Prop :=
  ∀ i, ∑ j : Fin (r i), ν ⟨i, j⟩ = 1

/-- 定義8.5 の操作・量それぞれに固有の入力リストで単項式を検査する。 -/
def Allowed {sig : Signature.{u}} {rank : sig.SortType → ℕ} {d : PrimitiveDegreeBounds sig} :
    BoundedPrimitiveCoefficientIndex rank d → Prop
  | .inl a => OnePerInput a.2.2.val
  | .inr a => OnePerInput a.2.2.val

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] {P : PolynomialDiagramSpec k}

/-- 構成14.10c のテンソル条件。行列・パラメータには追加条件を課さない。 -/
def IsTensor (x : P.RawData R) : Prop :=
  ∀ v i, ¬ Allowed i → x.coefficients v i = 0

/-- 元の方程式を左側に保ち、右側に各禁止座標の変数そのものを追加する。 -/
def spec (P : PolynomialDiagramSpec k) : PolynomialDiagramSpec k :=
  { P with
    EquationName := P.EquationName ⊕
      (Σ v : P.shape.Vertex, {i : BoundedPrimitiveCoefficientIndex (P.rank v) (P.degree v) //
        ¬ Allowed i})
    equationFinite := by infer_instance
    extraEquation := Sum.elim P.extraEquation (fun p => X (.inl ⟨p.1, p.2.val⟩)) }

/-- 同じ生の係数・行列・パラメータを追加方程式のある表示で読む。 -/
def packData (x : P.RawData R) : (spec P).RawData R :=
  ⟨x.coefficients, x.matrices, x.parameters⟩

omit [CommRing R] in
/-- 追加方程式の有無は各座標の読み出しに影響しない。 -/
theorem pack_coordinates (x : P.RawData R) : (packData x).coordinates = x.coordinates := by
  funext i
  rcases i with ⟨v, c⟩ | (⟨e, s, i, j⟩ | ⟨p, i⟩) <;> rfl

/-- 追加方程式を忘れた表示に全ての成分を戻す。 -/
def forgetData (x : (spec P).RawData R) : P.RawData R :=
  ⟨x.coefficients, x.matrices, x.parameters⟩

omit [CommRing R] in
/-- 元の表示に戻した座標も同じ値を与える。 -/
theorem forget_coordinates (x : (spec P).RawData R) :
    (forgetData x).coordinates = x.coordinates :=
  (pack_coordinates (forgetData x)).symm

variable [Algebra k R] [Algebra k S]

/-- 追加前後の方程式の解を同じ座標で比較する。係数環の元の分離性は要らない。 -/
theorem spec_iff (x : P.RawData R) :
    (∀ i, aeval x.coordinates ((spec P).extraEquation i) = 0) ↔
      (∀ i, aeval x.coordinates (P.extraEquation i) = 0) ∧ IsTensor x := by
  constructor
  · intro h
    refine ⟨fun i => h (.inl i), ?_⟩
    intro v i hi
    have e := h (.inr ⟨v, i, hi⟩)
    change aeval x.coordinates (X (.inl ⟨v, i⟩) : MvPolynomial P.Coordinate k) = 0 at e
    rw [aeval_X] at e
    exact e
  · rintro ⟨h, ht⟩ (i | ⟨v, i, hi⟩)
    · exact h i
    · change aeval x.coordinates (X (.inl ⟨v, i⟩) : MvPolynomial P.Coordinate k) = 0
      rw [aeval_X]
      exact ht v i hi

/-- 構成14.10c の環射は各禁止座標の消滅を保存する。 -/
theorem IsTensor.mapCoefficients {x : P.RawData R} (h : IsTensor x) (b : R →ₐ[k] S) :
    IsTensor (x.mapCoefficients b) := by
  intro v i hi
  exact (congrArg b (h v i hi)).trans (map_zero b)

/-- 元の候補に戻しても、全ての行列と単元の逆元をそのまま保持する。 -/
def forget (c : CandidateDiagram (spec P) R) : CandidateDiagram P R where
  data := forgetData c.data
  laws := c.laws
  total := c.total
  quantity := c.quantity
  shared := c.shared
  relations := c.relations
  fixed := c.fixed
  equations i := by rw [forget_coordinates]; exact c.equations (.inl i)
  unitInverse := c.unitInverse
  unitEquation := by rw [forget_coordinates]; exact c.unitEquation

/-- 追加条件を忘れた候補の実際の配列はテンソル条件を満たす。 -/
theorem forget_isTensor (c : CandidateDiagram (spec P) R) : IsTensor (forget c).data :=
  ((spec_iff (forgetData c.data)).mp (by rw [forget_coordinates]; exact c.equations)).2

/-- 元の候補のテンソル条件から追加方程式を検証して候補を構成する。 -/
def pack (c : CandidateDiagram P R) (h : IsTensor c.data) : CandidateDiagram (spec P) R where
  data := packData c.data
  laws := c.laws
  total := c.total
  quantity := c.quantity
  shared := c.shared
  relations := c.relations
  fixed := c.fixed
  equations := by
    rw [pack_coordinates]
    exact (spec_iff c.data).mpr ⟨c.equations, h⟩
  unitInverse := c.unitInverse
  unitEquation := by rw [pack_coordinates]; exact c.unitEquation

/-- 構成14.10c の有限自由テンソル記録は、定義8.5 の候補のうち
入力位置ごとの次数条件を満たすものに正確に対応する。 -/
def candidateEquiv (P : PolynomialDiagramSpec k) (R : Type u) [CommRing R] [Algebra k R] :
    CandidateDiagram (spec P) R ≃ {c : CandidateDiagram P R // IsTensor c.data} where
  toFun c := ⟨forget c, forget_isTensor c⟩
  invFun c := pack c.val c.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- 構成14.10c の候補の同定は任意の係数変更と可換である。 -/
theorem candidateEquiv_mapCoefficients (c : CandidateDiagram (spec P) R) (b : R →ₐ[k] S) :
    candidateEquiv P S (c.mapCoefficients b) =
      ⟨((candidateEquiv P R c).val.mapCoefficients b),
        (candidateEquiv P R c).property.mapCoefficients b⟩ := rfl

end SHIGURE.Transport.Constraint.Tensor
