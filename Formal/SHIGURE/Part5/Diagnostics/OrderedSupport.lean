import Formal.SHIGURE.Part5.Diagnostics.OrderedInput

/-!
# 構成16.2a　所属情報による二重・三重交差の復元

## Implementation notes

構成16.2a の有限全順序付き被覆を用いる。所属記録からこの被覆の所属列を
取り出す写像 `get` を指定すれば、複数の段階の所属を保持したまま各段で比較できる。
一般には像を取る操作は交差を保たない。そこでまず逆像を取って同一の Source の
可読性を調べ、最後に実現像への全射性を使って定義16.1 の支持との等式に戻す。
-/

open SHIGURE.DeclarationContext
universe u w x y z
namespace SHIGURE.Diagnostic.Refinement

variable {S L : Type w} {W : L → Type x} (D : ReadingData S L W)
  {R : Type y} {B : Type z} (r : S → R) (b : S → B)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (C : DeclarationCover U) [LinearOrder C.Index] [Finite C.Index]
  (refs : S → Set (Declaration P))
  (get : B → C.Index → Prop) (h : ∀ s, get (b s) = bits C refs s)

include h

/-- 構成16.2a の所属列から二重交差で読める Source を復元する。
両端での逆像の等式は `preimage_vertex` で得る。 -/
theorem preimage_edge (e : Ordered.Edge C.Index) :
    read D r b ⁻¹' (Support.generated (Ordered.cells C.Index) (vertices D r b C refs)).e e =
      {s | closure (refs s) ≤ (diagram C).edge e} := by
  have hv (i : C.Index) : read D r b ⁻¹' vertices D r b C refs i = readable C refs i :=
    preimage_vertex D r b C refs get h i
  rw [Support.generated_e, Set.preimage_inter, hv, hv]
  exact Set.ext fun s => ((diagram C).le_edge_iff (closure (refs s)) e).symm

/-- 構成16.2a の所属列から三重交差で読める Source を復元する。
三辺での可読性には `preimage_edge` と定義16.1 の宣言交差の包含を使う。 -/
theorem preimage_face (f : Ordered.Face C.Index) :
    read D r b ⁻¹' (Support.generated (Ordered.cells C.Index) (vertices D r b C refs)).f f =
      {s | closure (refs s) ≤ (diagram C).face f} := by
  simp only [Support.generated_f, Set.preimage_inter, preimage_edge D r b C refs get h]
  apply Set.ext
  intro s
  exact ⟨fun hs => le_inter hs.1.1 hs.2, fun hs =>
    ⟨⟨le_trans hs ((diagram C).face_first f), le_trans hs ((diagram C).face_middle f)⟩,
      le_trans hs ((diagram C).face_last f)⟩⟩

variable [Finite S] [Finite L]

/-- 構成16.2a の所属列を持つ有限入力で、交差生成した全支持は定義16.1 の
宣言交差上の支持と一致する。全射性は `onto` から従う。 -/
theorem input_support_eq :
    (input D r b C refs).support = (diagram C).support refs (read D r b) := by
  rw [input_support]
  apply Support.ext
  · intro i
    rfl
  · intro e
    refine (Set.image_preimage_eq _ (onto D r b)).symm.trans ?_
    rw [preimage_edge D r b C refs get h]
    rfl
  · intro f
    refine (Set.image_preimage_eq _ (onto D r b)).symm.trans ?_
    rw [preimage_face D r b C refs get h]
    rfl

end SHIGURE.Diagnostic.Refinement
