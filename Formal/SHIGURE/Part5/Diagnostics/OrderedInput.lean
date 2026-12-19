import Formal.SHIGURE.Part5.Diagnostics.OrderedReading
import Formal.SHIGURE.Part5.Diagnostics.CellMapSupport

/-!
# 構成16.2a　被覆を診断複体へ送る

## Implementation notes

被覆元の添字を頂点に用い、交差に昇順の出現を割り当てる。所属列が増えても頂点支持の像の定義と三項の微分を変えずに使える。
-/

open CategoryTheory SHIGURE.DeclarationContext
universe u v w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {S L : Type w} {W : L → Type x} (D : ReadingData S L W)
  {R : Type y} {B : Type z} (r : S → R) (b : S → B)

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (C : DeclarationCover U) [LinearOrder C.Index] [Finite C.Index]
  (refs : S → Set (Declaration P))

/-- 構成16.2a の宣言交差を定義16.1 の被覆セルに載せる。 -/
def diagram : CoverCells C := ⟨Ordered.cells C.Index, Equiv.refl _⟩

/-- 構成16.2a の頂点支持。 -/
def vertices (i : C.Index) := read D r b '' readable C refs i

omit [LinearOrder C.Index] [Finite C.Index] in
/-- 構成16.2a の頂点支持に所属することを Source で表す。 -/
theorem mem_vertices (i : C.Index) (t : Set.range (raw D r b)) :
    t ∈ vertices D r b C refs i ↔ ∃ s, closure (refs s) ≤ C.piece i ∧ read D r b s = t := Iff.rfl

variable [Finite S] [Finite L]

/-- 構成16.2a の所属情報付き入力。十分性は全ての評価値を含めたことから従う。 -/
def input : Input D (Ordered.cells C.Index) (Set.range (raw D r b)) where
  q := read D r b
  surj := onto D r b
  sufficient := sufficient D r b
  support := Support.generated _ (vertices D r b C refs)
  mono := Support.generated_mono _

/-- 構成16.2a の入力の reading は実現像への全射。 -/
theorem input_q : (input D r b C refs).q = read D r b := rfl

/-- 構成16.2a の入力の支持は頂点から交差生成する。 -/
theorem input_support :
    (input D r b C refs).support = Support.generated (Ordered.cells C.Index)
      (vertices D r b C refs) := rfl

end SHIGURE.Diagnostic.Refinement
