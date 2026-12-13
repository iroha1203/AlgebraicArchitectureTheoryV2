import Formal.SHIGURE.Part3.SemanticChanges.RetainedPrimitiveState
import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedCoefficient

/-! # 定理7.6 における通常 Tensor の支持付き固定解釈の運搬

## Implementation notes

定理7.6の比較の入力を両端のモデル射同値と既存の引き戻し比較にそろえる。
両端を同じモデルに限定すると、全比較を運ぶことができない。
-/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained

open CategoryTheory TensorRealization
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (U : ChosenContextFamily ident) (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K)

variable {i l : J} (f : i ⟶ l)
local notation "pull[" X "," t "," Q "," d "]" => pullback ident X names (@kept) t Q d f
local notation "read[" X "," t "," Q "," d "]" => retainedStateEquiv ident X names (@kept) t Q d f

/-- Theorem 7.6 coefficient evaluation. Apply scalar extension at the two endpoints and use the
pullback comparison χ to align the state targets. -/
def retainedStateCoefficientEvaluation {S : CommAlgCat.{u} k} (b : R ⟶ S) :=
  FixedPrimitiveChange.transportEvaluation
    (F := pull[U, (@trees), R, D]) (G := pull[U, (@trees), S, ((fixedDataChange b).obj D)])
    (read[U, (@trees), R, D]) (read[U, (@trees), S, ((fixedDataChange b).obj D)])
    (coefficientAt ident U names b D i) (coefficientAt ident U names b D l)
    (coefficientChi ident U names (@kept) (@trees) b D f)

variable {V : ChosenContextFamily ident} (inside : U ≤ V)
  (treesV : ∀ {p q : J} (g : p ⟶ q), ComparisonSupported (kept g)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names p))
      (B := A.presentation p) (names p) (names p) (V.val p)) (V.val q))

/-- Theorem 7.6 context evaluation. The supported inclusions at the two indices and their pullback
comparison transport the entire fixed comparison square. -/
def retainedStateContextEvaluation :=
  FixedPrimitiveChange.transportEvaluation
    (F := pull[V, (@treesV), R, D]) (G := pull[U, (@trees), R, D])
    (read[V, (@treesV), R, D]) (read[U, (@trees), R, D])
    (nestedContextAt (names i) (inside i) R D) (nestedContextAt (names l) (inside l) R D)
    (nestedContextChi ident inside names (@kept) (@trees) (@treesV) R D f)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
