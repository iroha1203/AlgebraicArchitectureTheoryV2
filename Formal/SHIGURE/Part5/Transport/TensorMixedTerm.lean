import Formal.SHIGURE.Part5.Transport.TensorPairValues

/-!
# 定理14.2　部分操作を片方の入力に適用する翻訳

## Implementation notes

四つの sort を別々に保ち、二項の部分操作 q(x,z) を m(p(x),z) と読む。
一項の部分操作 p を全域操作に取り替えず、指定グラフを z の恒等グラフと
テンソル積にしてから、二項の全域操作 m の像を取る。
-/

open scoped TensorProduct
noncomputable section
namespace SHIGURE.Transport.TensorClause.Mixed
open TensorRealization TensorDomainStructure

/-- X, Y, Z, W の順に番号を付ける。原始操作は p と m の二つ。 -/
def target : Signature.{0} where
  SortType := Fin 4
  Partial := Unit
  Total := Unit
  Rel := Empty
  Quantity := Empty
  partialArity _ := ⟨[0], 1⟩
  totalArity _ := ⟨[1,2], 3⟩
  relInputs := Empty.elim
  quantityArity := Empty.elim

/-- 二項の部分操作 q の署名。 -/
def source : Signature.{0} where
  SortType := Fin 4
  Partial := Unit
  Total := Empty
  Rel := Empty
  Quantity := Empty
  partialArity _ := ⟨[0,2], 3⟩
  totalArity := Empty.elim
  relInputs := Empty.elim
  quantityArity := Empty.elim

/-- 各一変数の入力を順に一つの文脈へ入れる。 -/
def two (x z : Fin 4) :
    TensorPosition [x] ⊕ TensorPosition [z] ≃ TensorPosition [x,z] where
  toFun
    | .inl _ => ⟨x,.here⟩
    | .inr _ => ⟨z,.there .here⟩
  invFun
    | ⟨_,.here⟩ => .inl ⟨x,.here⟩
    | ⟨_,.there _⟩ => .inr ⟨z,.here⟩
  left_inv := by
    rintro (⟨_,i⟩|⟨_,i⟩) <;> cases i with
    | here => rfl
    | there i => exact nomatch i
  right_inv := by
    rintro ⟨_,i⟩
    cases i with
    | here => rfl
    | there i =>
      cases i with
      | here => rfl
      | there i => exact nomatch i

/-- 二つの入力は元の sort を保つ。 -/
theorem two_sorts (x z : Fin 4) (i : TensorPosition [x] ⊕ TensorPosition [z]) :
    Sum.elim Sigma.fst Sigma.fst i = (two x z i).1 := by
  rcases i with (⟨_,i⟩|⟨_,i⟩) <;> cases i with
  | here => rfl
  | there i => exact nomatch i

/-- 翻訳する sort は同じ名前を使う。 -/
def names : SemanticChanges.TensorTheory.Substitution ℤ source target where
  onSort := id
  total f := Empty.elim f
  quantity q := Empty.elim q

/-- 第一の入力は p の出力、第二は元の Z の入力。 -/
def multiply : TensorExpression ℤ target
    (.tensor (.sort (1 : Fin 4)) (.arguments [(2 : Fin 4)])) (.sort (3 : Fin 4)) :=
  .comp (.tensor (TensorExpression.singleArgument (R := ℤ) (sig := target) (1 : Fin 4)) (.id _))
    (.comp (.combineArguments (two 1 2) (two_sorts 1 2)) (.total ()))

/-- グラフをテンソル積で合わせ、積 m の値に移す。 -/
def mixed : Constraint ℤ (S := source) (T := target) names.onSort
    (.pair (.shape (.tensor (.arguments [(0 : Fin 4)]) (.arguments [(2 : Fin 4)])))
      (.shape (.sort (3 : Fin 4)))) :=
  .image (.pair (.fst _ _) (.comp (.expr multiply) (.snd _ _)))
    (.tensor (.graph ()) (diagonal _ _))

/-- q の入力文脈を二つの位置に分けて混合項のグラフを引き戻す。 -/
def translation : Translation names where
  rel r := Empty.elim r
  graph _ := .preimage (.pair (.comp (.expr (.splitArguments (two 0 2) (two_sorts 0 2)))
    (.comp (.rename _) (.fst _ _))) (.snd _ _)) mixed

end SHIGURE.Transport.TensorClause.Mixed
