import Formal.SHIGURE.Part5.Diagnostics.OrderedRename

/-!
# 構成16.2a　名前替えと診断入力の同定

## Implementation notes

Source を全単射で引き戻した後、各頂点で同じ事実が読めるため、交差生成した入力も同じになる。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {A B : Vocabulary I} (n : A ≅ B)
  {S L : Type w} {W : L → Type x} (D : ReadingData S L W)
  {R : Type y} (r : S → R) {U : DeclarationContext A.P}
  (C F : DeclarationCover U) [LinearOrder C.Index] [Finite C.Index]
  (refs : S → Set (Declaration A.P)) (refs' : S → Set (Declaration B.P))
  (hr : ∀ s, refs' s = Exact.declarations n '' refs s)

/-- 構成16.2a の定義16.1 への入力の外延性。 -/
theorem input_ext {T : Type*} {M : Cells.{u}} {P Q : Input D M T}
    (e : P.q = Q.q) (h : P.support = Q.support) : P = Q := by
  cases P
  cases Q
  cases e
  cases h
  rfl

variable [Finite S] [Finite L]

include hr in
/-- 構成16.2a の指定値を引き戻したときの診断入力。参照集合は各原始宣言を移した像。 -/
theorem move_input {H : Type z} (b : S → H) :
    letI : LinearOrder (moveCover n C).Index := inferInstanceAs (LinearOrder C.Index)
    letI : Finite (moveCover n C).Index := inferInstanceAs (Finite C.Index)
    input D r b (moveCover n C) refs' = input D r b C refs := by
  letI : LinearOrder (moveCover n C).Index := inferInstanceAs (LinearOrder C.Index)
  letI : Finite (moveCover n C).Index := inferInstanceAs (Finite C.Index)
  apply input_ext D
  · rfl
  rw [input_support, input_support]
  have hv : vertices D r b (moveCover n C) refs' = vertices D r b C refs := by
    funext i
    exact congrArg (Set.image (read D r b)) (Set.ext fun s =>
      Iff.of_eq (congrFun (congrFun (move_bits (Equiv.refl S) n C refs refs' hr) s) i))
  rw [hv]
  rfl

end SHIGURE.Diagnostic.Refinement
