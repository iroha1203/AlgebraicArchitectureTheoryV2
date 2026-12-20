import Formal.SHIGURE.Part5.Geometry.ScalarRegular

/-!
# 定理D.3　指定生成元を持つ単項演算の署名

## Implementation notes

各変数に一つの単項線形演算を置く。階数と指定生成元数がともに一なので、
第6章のチャートの一列は指定生成元そのものである。多項式の乗算には単項演算の
合成を用い、定数項には指定されたスカラー倍を用いる。
-/

open SHIGURE.TensorRealization SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Line

variable {m : ℕ} {k R : Type u}

/-- 定理D.3 の一つの sort と m 個の単項線形演算。 -/
def signature (m : ℕ) : Signature.{u} where
  SortType := PUnit.{u+1}
  Total := ULift.{u} (Fin m)
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity _ := ⟨[PUnit.unit], PUnit.unit⟩
  relInputs := PEmpty.elim
  partialArity := PEmpty.elim
  quantityArity := PEmpty.elim

/-- 定理D.3 の階数と基底をなす指定生成元数。 -/
abbrev rank (m : ℕ) (_ : (signature.{u} m).SortType) := 1

/-- 定理D.3 の生成元を選ぶ第6章の唯一のチャート。 -/
def chart (m : ℕ) : ChartIndex (sig := signature.{u} m) (rank m) (rank m) :=
  fun _ => (OrderIso.refl _).toOrderEmbedding

/-- 定理D.3 の単項の原始式。 -/
abbrev Term (k : Type u) (m : ℕ) :=
  PolynomialTerm k (signature m) [PUnit.unit] PUnit.unit

/-- 定理D.3 の単項演算の合成。 -/
def act (i : Fin m) (t : Term k m) : Term k m :=
  .total (ULift.up i) (fun j => by cases j with | mk s v => cases s; exact t)

/-- 定理D.3 の項の唯一の入力座標。 -/
def coord (m : ℕ) : PolynomialInputCoordinates (sig := signature.{u} m) (rank m) [PUnit.unit] :=
  ⟨⟨_, .here⟩, 0⟩

variable [CommRing R] (M : TensorStructure R (signature m))
  (b : ∀ s, Module.Basis (Fin (rank m s)) R (M.carrier s))

/-- 定理D.3 の表式 uᵢ(e) = xᵢ e に現れる係数。実際の演算を基底に作用させる。 -/
def scalar (i : Fin m) : R :=
  (b PUnit.unit).repr (M.total (ULift.up i) (fun j => b j.1 0)) 0

/-- 定理D.3 の単項演算の係数は基底上で指定した値を与える。 -/
theorem scalar_smul (i : Fin m) :
    scalar M b i • b PUnit.unit 0 = M.total (ULift.up i) (fun j => b j.1 0) := by
  simpa [scalar, Fintype.sum_unique] using
    (b PUnit.unit).sum_repr (M.total (ULift.up i) (fun j => b j.1 0))

end SHIGURE.Diagnostic.Line
