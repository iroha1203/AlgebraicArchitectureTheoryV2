import Formal.SHIGURE.Part5.Diagnostics.OrderedMoveCompare

/-!
# 構成16.2a　完全対応での二段階細分

## Implementation notes

宣言の全単射で各段の所属情報を同定する。観測値と Source は引き戻して命題16.2 と同じ入力型を使う。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {A B : Vocabulary I} (n : A ≅ B)
  {S L : Type w} [Finite S] [Finite L] {W : L → Type x} (D : ReadingData S L W)
  {R : Type y} (r : S → R) {U : DeclarationContext A.P}
  (C F : DeclarationCover U) [LinearOrder C.Index] [Finite C.Index]
  [LinearOrder F.Index] [Finite F.Index]
  (refs : S → Set (Declaration A.P)) (refs' : S → Set (Declaration B.P))
  (hr : ∀ s, refs' s = Exact.declarations n '' refs s)

include hr in
/-- 構成16.2a の完全名前替えで、所属列を含む二段階細分の比較が保存される。
原始観測と評価は名前替えで同定済みとし、移動先の所属をそこで改めて計算する。 -/
theorem move_comparePair {R' : Type*} (p : R → R')
    (a : F.Index → C.Index) (ha : Monotone a)
    (sub : ∀ i, F.piece i ≤ C.piece (a i)) (Λ : Type*) [CommRing Λ] :
    letI : LinearOrder (moveCover n C).Index := inferInstanceAs (LinearOrder C.Index)
    letI : Finite (moveCover n C).Index := inferInstanceAs (Finite C.Index)
    letI : LinearOrder (moveCover n F).Index := inferInstanceAs (LinearOrder F.Index)
    letI : Finite (moveCover n F).Index := inferInstanceAs (Finite F.Index)
    HEq (comparePair D r p (moveCover n C) (moveCover n F) refs' a ha (fun i _ h => sub i h) Λ)
      (comparePair D r p C F refs a ha sub Λ) := by
  letI : LinearOrder (moveCover n C).Index := inferInstanceAs (LinearOrder C.Index)
  letI : Finite (moveCover n C).Index := inferInstanceAs (Finite C.Index)
  letI : LinearOrder (moveCover n F).Index := inferInstanceAs (LinearOrder F.Index)
  letI : Finite (moveCover n F).Index := inferInstanceAs (Finite F.Index)
  have ec : bits (moveCover n C) refs' = bits C refs := move_bits (Equiv.refl S) n C refs refs' hr
  have ef : bits (moveCover n F) refs' = bits F refs := move_bits (Equiv.refl S) n F refs refs' hr
  have eb : (fun s => (bits (moveCover n C) refs' s, bits (moveCover n F) refs' s)) =
      (fun s => (bits C refs s, bits F refs s)) := by rw [ec, ef]
  have aux (b b' : S → (C.Index → Prop) × (F.Index → Prop)) (h : b = b') :
      HEq (compare D r b (moveCover n C) (moveCover n F) refs' (p ∘ r) (Prod.fst ∘ b) a ha
        (fun i _ h => sub i h) (project D r b p Prod.fst) (read_project D r b p Prod.fst) Λ)
        (compare D r b' C F refs (p ∘ r) (Prod.fst ∘ b') a ha sub
          (project D r b' p Prod.fst) (read_project D r b' p Prod.fst) Λ) := by
    cases h
    exact move_compare n D r C F refs refs' hr p b Prod.fst a ha sub Λ
  exact aux _ _ eb

end SHIGURE.Diagnostic.Refinement
