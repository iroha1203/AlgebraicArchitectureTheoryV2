import Formal.SHIGURE.Part5.Diagnostics.OrderedRowData

/-!
# 構成16.2a　任意の行の細分比較

## Implementation notes

宣言の像、観測と評価を別々に計算し、同じ位置と共通の評価に戻す。原始記録の種類・個数は Source ごとに変えてよい。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {K : I → Type u} {X Y : Total K (native I)} (e : X ≅ Y)
  {S L : Type w} {J : S → Type y} (k : ∀ s, J s → Slot X)
  (rows : ∀ s, Entries k s) {W : L → Type x} {E : L → Type z}
  (expr : ∀ l, E l) (val : ∀ l, E l → ∀ s, Entries k s → W l)
  {B : Type*} (obs : ∀ s, Entries k s → B)

/-- 構成16.2a の完全な名前替え。第14章の実現同型で記録と被覆を同時に運び、
任意の指定評価族と原始観測の全単射に沿う移送を使い、同じ細分比較を得る。 -/
theorem rows_compare [Finite S] [Finite L] {V : DeclarationContext X.obj.lang.P}
    (C F : DeclarationCover V) [LinearOrder C.Index] [Finite C.Index]
    [LinearOrder F.Index] [Finite F.Index] {A : Type*} (g : B → A)
    (j : F.Index → C.Index) (hj : Monotone j) (sub : ∀ i, F.piece i ≤ C.piece (j i))
    (Λ : Type*) [CommRing Λ] :
    let n := voc e
    let ks := moveSlots e k
    let ys := moveRows e k rows
    letI : LinearOrder (moveCover n C).Index := inferInstanceAs (LinearOrder C.Index)
    letI : Finite (moveCover n C).Index := inferInstanceAs (Finite C.Index)
    letI : LinearOrder (moveCover n F).Index := inferInstanceAs (LinearOrder F.Index)
    letI : Finite (moveCover n F).Index := inferInstanceAs (Finite F.Index)
    HEq (comparePair (rowData ks ys expr (fun l a => moveRead e k (val l a)))
      (fun s => moveRead e k obs s (ys s)) g (moveCover n C) (moveCover n F)
      (rowRefs ks ys) j hj (fun i _ h => sub i h) Λ)
      (comparePair (rowData k rows expr val) (fun s => obs s (rows s)) g C F
        (rowRefs k rows) j hj sub Λ) := by
  dsimp only
  rw [moveData_eq, moveRead_eq]
  exact move_comparePair (voc e) _ _ C F _ _ (rowRefs_move e k rows) g j hj sub Λ

end SHIGURE.Diagnostic.Refinement
