import Formal.SHIGURE.Part5.Transport.TensorPairGraphs
import Formal.SHIGURE.Part5.Transport.TensorDomains
import Formal.SHIGURE.Part5.Transport.FlatDomains

/-!
# 定理14.2　指定部分加群とグラフによる翻訳

## Implementation notes

翻訳先の図式を与える前に構文を固定する。各入力テンソルを第7章の
並べ替えで翻訳先のテンソル式に渡す。有限直積はグラフの座標と
存在量化の証人に使い、部分操作の定義可能性と値を同時に保持する。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R : Type u} [CommRing k] [CommRing R] {S T : Signature.{u}}

/-- 入力の元の順序、翻訳先のテンソル型、有限直積。 -/
inductive Space (S T : Signature.{u}) where
  /-- 翻訳前のリストで添字付ける入力テンソル。 -/
  | inputs (Γ : List S.SortType)
  /-- 翻訳後のテンソル式の型。 -/
  | shape (X : TensorShape T.SortType)
  /-- グラフの入出力または自由変数と束縛変数。 -/
  | pair (X Y : Space S T)

/-- 係数を持つ線形項。積の射影と対によって中間値を参照する。 -/
inductive Term (k : Type u) [CommRing k] (σ : S.SortType → T.SortType) :
    Space S T → Space S T → Type u where
  /-- 第7章の入力の並べ替え。 -/
  | rename (Γ) : Term k σ (.inputs Γ) (.shape (.arguments (Γ.map σ)))
  /-- 第4章のテンソル式。 -/
  | expr {X Y} (e : TensorExpression k T X Y) : Term k σ (.shape X) (.shape Y)
  /-- 左射影。 -/
  | fst (X Y) : Term k σ (.pair X Y) X
  /-- 右射影。 -/
  | snd (X Y) : Term k σ (.pair X Y) Y
  /-- 対。 -/
  | pair {X Y Z} (f : Term k σ X Y) (g : Term k σ X Z) : Term k σ X (.pair Y Z)
  /-- 写像の合成。 -/
  | comp {X Y Z} (g : Term k σ Y Z) (f : Term k σ X Y) : Term k σ X Z
  /-- 和。 -/
  | add {X Y} (f g : Term k σ X Y) : Term k σ X Y
  /-- スカラー倍。 -/
  | smul {X Y} (r : k) (f : Term k σ X Y) : Term k σ X Y

/-- 部分加群の式。等式は二項の差の核、存在量化は射影の像とする。 -/
inductive Constraint (k : Type u) [CommRing k] (σ : S.SortType → T.SortType) :
    Space S T → Type u where
  /-- 翻訳先の関係。 -/
  | rel (r : T.Rel) : Constraint k σ (.shape (.arguments (T.relInputs r)))
  /-- 翻訳先の部分操作のグラフ。 -/
  | graph (p : T.Partial) : Constraint k σ
      (.pair (.shape (.arguments (T.partialArity p).inputs)) (.shape (.sort (T.partialArity p).output)))
  /-- グラフのテンソル積。両方の入力と両方の値をそれぞれ合わせる。 -/
  | tensor {X Y Z W}
      (p : Constraint k σ (.pair (.shape X) (.shape Y)))
      (q : Constraint k σ (.pair (.shape Z) (.shape W))) :
      Constraint k σ (.pair (.shape (.tensor X Z)) (.shape (.tensor Y W)))
  /-- 線形項の核。 -/
  | ker {X Y} (f : Term k σ X Y) : Constraint k σ X
  /-- 交差。 -/
  | both {X} (p q : Constraint k σ X) : Constraint k σ X
  /-- 像。 -/
  | image {X Y} (f : Term k σ X Y) (p : Constraint k σ X) : Constraint k σ Y
  /-- 逆像。 -/
  | preimage {X Y} (f : Term k σ X Y) (p : Constraint k σ Y) : Constraint k σ X

variable {σ : S.SortType → T.SortType} {X Y : Space S T}

/-- 各図式で型を解釈する。 -/
def Space.module (σ : S.SortType → T.SortType) (A : Diagrams k T) :
    Space S T → ModuleCat.{u} k
  | .inputs Γ => ModuleCat.of k (InputTensor k (A.carrier ∘ σ) Γ)
  | .shape X => X.module A.toTensorStructure
  | .pair X Y => ModuleCat.of k (X.module σ A × Y.module σ A)

/-- 係数変更した図式で各型を比較する。直積は出力や証人をあわせて運ぶ。 -/
def Space.extend (R : Type u) [CommRing R] [Algebra k R] (σ : S.SortType → T.SortType)
    (A : Diagrams k T) (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R)) :
    (X : Space S T) → (R ⊗[k] X.module σ A) ≃ₗ[R]
      X.module σ (extendTensorAt R A h)
  | .inputs Γ => inputTensorBaseChange k (A.carrier ∘ σ) R Γ
  | .shape X => shapeBaseChange A.toTensorStructure X
  | .pair X Y => (TensorProduct.prodRight k R R (X.module σ A) (Y.module σ A)).trans
      ((X.extend R σ A h).prodCongr (Y.extend R σ A h))

/-- 項の再帰的評価。 -/
def Term.eval (A : Diagrams k T) :
    {X Y : Space S T} → Term k σ X Y → (X.module σ A →ₗ[k] Y.module σ A)
  | _, _, .rename Γ => (renamedArgumentsEquiv (S := S) A.toTensorStructure σ Γ).toLinearMap
  | _, _, .expr e => e.eval A.toTensorStructure
  | _, _, .fst _ _ => LinearMap.fst _ _ _
  | _, _, .snd _ _ => LinearMap.snd _ _ _
  | _, _, .pair f g => (f.eval A).prod (g.eval A)
  | _, _, .comp g f => (g.eval A).comp (f.eval A)
  | _, _, .add f g => f.eval A + g.eval A
  | _, _, .smul r f => r • f.eval A

/-- 部分操作の線形グラフ。入力テンソルの線形結合も含む。 -/
def valueGraph {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (D : Submodule k M) (v : D →ₗ[k] N) : Submodule k (M × N) :=
  LinearMap.range (D.subtype.prod v)

/-- 図式内で指定した部分加群とその上の写像から式を評価する。 -/
def Constraint.eval (A : Diagrams k T) :
    {X : Space S T} → Constraint k σ X → Submodule k (X.module σ A)
  | _, .rel r => A.rel r
  | _, .graph p => valueGraph (A.dom p) (A.partialValue p)
  | _, .tensor p q => Submodule.map₂ tensorPairs (p.eval A) (q.eval A)
  | _, .ker f => LinearMap.ker (f.eval A)
  | _, .both p q => p.eval A ⊓ q.eval A
  | _, .image f p => (p.eval A).map (f.eval A)
  | _, .preimage f p => (p.eval A).comap (f.eval A)

/-- 翻訳に使う係数だけを変更し、操作と量の名前は固定する。 -/
def Term.change (b : k →+* R) :
    {X Y : Space S T} → Term k σ X Y → Term R σ X Y
  | _, _, .rename Γ => .rename Γ
  | _, _, .expr e => .expr (e.mapScalars b)
  | _, _, .fst X Y => .fst X Y
  | _, _, .snd X Y => .snd X Y
  | _, _, .pair f g => .pair (f.change b) (g.change b)
  | _, _, .comp g f => .comp (g.change b) (f.change b)
  | _, _, .add f g => .add (f.change b) (g.change b)
  | _, _, .smul r f => .smul (b r) (f.change b)

/-- 変更先でも同じ式を使い、そこで原始関係とグラフを読む。 -/
def Constraint.change (b : k →+* R) :
    {X : Space S T} → Constraint k σ X → Constraint R σ X
  | _, .rel r => .rel r
  | _, .graph p => .graph p
  | _, .tensor p q => .tensor (p.change b) (q.change b)
  | _, .ker f => .ker (f.change b)
  | _, .both p q => .both (p.change b) (q.change b)
  | _, .image f p => .image (f.change b) (p.change b)
  | _, .preimage f p => .preimage (f.change b) (p.change b)

/-- 定理14.2の核と交差の条件。逆像には商射と合成した写像の核を使う。
像と原始宣言には新たな条件を置かない。 -/
def Constraint.Compatible (R : Type u) [CommRing R] [Algebra k R] (A : Diagrams k T) :
    {X : Space S T} → Constraint k σ X → Prop
  | _, .rel _ | _, .graph _ => True
  | _, .tensor p q => p.Compatible R A ∧ q.Compatible R A
  | _, .ker f => (LinearMap.ker (f.eval A)).baseChange R = LinearMap.ker ((f.eval A).baseChange R)
  | _, .both p q => p.Compatible R A ∧ q.Compatible R A ∧
      (p.eval A ⊓ q.eval A).baseChange R = (p.eval A).baseChange R ⊓ (q.eval A).baseChange R
  | _, .image _ p => p.Compatible R A
  | _, .preimage f p => p.Compatible R A ∧
      let g := (p.eval A).mkQ.comp (f.eval A)
      (LinearMap.ker g).baseChange R = LinearMap.ker (g.baseChange R)

/-- 平坦な係数変更では全ての検査が通る。 -/
theorem Constraint.compatible_of_flat (R : Type u) [CommRing R] [Algebra k R] [Module.Flat k R]
    (A : Diagrams k T) (p : Constraint k σ X) : p.Compatible R A := by
  induction p with
  | rel | graph => trivial
  | tensor p q hp hq => exact ⟨hp, hq⟩
  | ker f => exact (LinearDomain.ker_baseChange R (f.eval A)).symm
  | both p q hp hq => exact ⟨hp, hq, LinearDomain.baseChange_inf R _ _⟩
  | image f p ih => exact ih
  | preimage f p ih => exact ⟨ih, (LinearDomain.ker_baseChange R ((p.eval A).mkQ.comp (f.eval A))).symm⟩

/-- 固定した翻訳。全域操作と量は第7章、関係と部分操作はグラフの式で指定する。 -/
structure Translation (i : SemanticChanges.TensorTheory.Substitution k S T) where
  /-- 関係の成立条件。 -/
  rel (r : S.Rel) : Constraint k i.onSort (.inputs (S.relInputs r))
  /-- 値グラフの成立条件。定義域はその第一射影の像である。 -/
  graph (p : S.Partial) : Constraint k i.onSort
    (.pair (.inputs (S.partialArity p).inputs) (.shape (.sort (i.onSort (S.partialArity p).output))))

variable {i : SemanticChanges.TensorTheory.Substitution k S T}

/-- 理論側の翻訳を先に固定してから全ての係数を送る。 -/
def Translation.change (d : Translation i) (b : k →+* R) : Translation (i.mapScalars b) where
  rel r := (d.rel r).change b
  graph p := (d.graph p).change b

/-- 部分グラフを入力テンソルへ射影した実際の定義域。 -/
def Translation.domain (d : Translation i) (A : Diagrams k T) (p : S.Partial) :
    Submodule k (InputTensor k (A.carrier ∘ i.onSort) (S.partialArity p).inputs) :=
  ((d.graph p).eval A).map (LinearMap.fst k _ _)

end SHIGURE.Transport.TensorClause
