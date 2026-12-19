import Formal.SHIGURE.Part5.Diagnostics.OrderedCells
import Formal.SHIGURE.Part5.Diagnostics.CoverCells
import Formal.SHIGURE.Part5.Diagnostics.LawFamily

/-!
# 構成16.2a　Law 値と所属列を備えた reading

## Implementation notes

原始観測と所属列の型を分離する。一段の所属指示関数または複数段の組を同じ型引数に載せることで、三段階の細分でも実現像を取り直すだけで済む。
-/

open CategoryTheory SHIGURE.DeclarationContext
universe u v w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {S L : Type w} {W : L → Type x} (D : ReadingData S L W)
  {R : Type y} {B : Type z} (r : S → R) (b : S → B)

/-- 構成16.2a の原始観測、全ての指定式の値、宣言支持の所属情報。 -/
def raw (s : S) : R × (∀ l, W l) × B := (r s, fun l => D.value l s, b s)

/-- 構成16.2a の実際に現れる三つ組を値域とする reading。 -/
def read : S → Set.range (raw D r b) := Set.rangeFactorization _

/-- 構成16.2a の reading の値。 -/
theorem read_val (s : S) : (read D r b s).val = (r s, fun l => D.value l s, b s) := rfl

/-- 構成16.2a の全射性は実現像を使うことで得る。 -/
theorem onto : Function.Surjective (read D r b) := Set.rangeFactorization_surjective

/-- 構成16.2a の十分性は第二成分から従う。 -/
theorem sufficient : Sufficient D.value (read D r b) :=
  fun l _ _ h => congrArg (fun t => t.val.2.1 l) h

/-- 構成16.2a の所属情報も reading から回収できる。 -/
theorem record_eq {s t : S} (h : read D r b s = read D r b t) : b s = b t :=
  congrArg (fun t => t.val.2.2) h

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (C : DeclarationCover U) (refs : S → Set (Declaration P))

/-- 構成16.2a の被覆元で読める Source。 -/
def readable (i : C.Index) : Set S := {s | closure (refs s) ≤ C.piece i}

/-- 構成16.2a の所属指示関数。真偽値を Prop として保持する。 -/
def bits (s : S) (i : C.Index) : Prop := s ∈ readable C refs i

/-- 構成16.2a の所属条件。 -/
theorem bits_iff (s : S) (i : C.Index) :
    bits C refs s i ↔ closure (refs s) ≤ C.piece i := Iff.rfl

/-- 構成16.2a の各段の所属列を含む reading では頂点支持の逆像が正確に一致する。 -/
theorem preimage_vertex (get : B → C.Index → Prop) (h : ∀ s, get (b s) = bits C refs s)
    (i : C.Index) : read D r b ⁻¹' (read D r b '' readable C refs i) = readable C refs i := by
  apply Set.Subset.antisymm _ (Set.subset_preimage_image ..)
  rintro s ⟨t, ht, he⟩
  have e : bits C refs t = bits C refs s := by rw [← h, ← h, record_eq D r b he]
  exact (congrFun e i).mp ht

end SHIGURE.Diagnostic.Refinement
