import Formal.SHIGURE.Part5.Diagnostics.OrderedMoveInput

/-!
# 構成16.2a　名前替えによる比較の一致

## Implementation notes

複体の型には元の宣言支持が現れる。両側で元の入力との一致を示した上で、型の異なる射を HEq で比較する。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

/-- 構成16.2a の同じセル像と粗視化で入力を同定すると命題16.2 の比較も一致する。 -/
theorem comparison_heq {S L : Type w} {W : L → Type*} {D : ReadingData S L W}
    {T U : Type*} {K M : Cells.{u}} {P P' : Input D K T} {Q Q' : Input D M U}
    (Λ : Type*) [CommRing Λ] (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hP : P = P') (hQ : Q = Q') (hq : Q.q = ρ ∘ P.q) (hq' : Q'.q = ρ ∘ P'.q)
    (hs : m.MapsSupport ρ P.support Q.support) (hs' : m.MapsSupport ρ P'.support Q'.support) :
    HEq (P.comparison Q Λ m ρ hq hm hs) (P'.comparison Q' Λ m ρ hq' hm hs') := by
  cases hP
  cases hQ
  rfl

variable {I : Type u} {A B : Vocabulary I} (n : A ≅ B)
  {S L : Type w} [Finite S] [Finite L] {W : L → Type x} (D : ReadingData S L W)
  {R : Type y} (r : S → R) {U : DeclarationContext A.P}
  (C F : DeclarationCover U) [LinearOrder C.Index] [Finite C.Index]
  [LinearOrder F.Index] [Finite F.Index]
  (refs : S → Set (Declaration A.P)) (refs' : S → Set (Declaration B.P))
  (hr : ∀ s, refs' s = Exact.declarations n '' refs s)

include hr in
/-- 構成16.2a の完全対応で二つの被覆と各 Source の参照を同時に運んだ場合の比較。
指定した評価と原始観測は全単射を使い元の型に引き戻しておく。 -/
theorem move_compare {R' H J : Type*} (p : R → R') (b : S → H) (g : H → J)
    (a : F.Index → C.Index) (ha : Monotone a)
    (sub : ∀ i, F.piece i ≤ C.piece (a i)) (Λ : Type*) [CommRing Λ] :
    letI : LinearOrder (moveCover n C).Index := inferInstanceAs (LinearOrder C.Index)
    letI : Finite (moveCover n C).Index := inferInstanceAs (Finite C.Index)
    letI : LinearOrder (moveCover n F).Index := inferInstanceAs (LinearOrder F.Index)
    letI : Finite (moveCover n F).Index := inferInstanceAs (Finite F.Index)
    HEq (compare D r b (moveCover n C) (moveCover n F) refs' (p ∘ r) (g ∘ b)
      a ha (fun i _ h => sub i h) (project D r b p g) (read_project D r b p g) Λ)
      (compare D r b C F refs (p ∘ r) (g ∘ b) a ha sub
        (project D r b p g) (read_project D r b p g) Λ) := by
  letI : LinearOrder (moveCover n C).Index := inferInstanceAs (LinearOrder C.Index)
  letI : Finite (moveCover n C).Index := inferInstanceAs (Finite C.Index)
  letI : LinearOrder (moveCover n F).Index := inferInstanceAs (LinearOrder F.Index)
  letI : Finite (moveCover n F).Index := inferInstanceAs (Finite F.Index)
  apply comparison_heq Λ (Ordered.map a) (project D r b p g) (Ordered.map_compatible ha)
    (move_input n D r F refs refs' hr b) (move_input n D (p ∘ r) C refs refs' hr (g ∘ b))
    (read_project D r b p g) (read_project D r b p g)

end SHIGURE.Diagnostic.Refinement
