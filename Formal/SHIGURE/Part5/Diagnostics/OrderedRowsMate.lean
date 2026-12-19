import Formal.SHIGURE.Part5.Diagnostics.OrderedRowsCompare
import Formal.SHIGURE.Part5.Diagnostics.OrderedMate

/-!
# 構成16.2a　完全な正方形における全記録の移送

## Implementation notes

定理15.2 の二経路を結ぶ同型に対して、量や Law の存在を仮定せずに行ごとの比較を適用する。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {K : I → Type u} {a b c d : Base K}
  {p : a ≅ b} {q : a ≅ c} {s : b ≅ d} {t : c ≅ d}

variable (P : FiberLift (Total.projection K (native I)) p)
  (Q : FiberLift (Total.projection K (native I)) q)
  (S : FiberLift (Total.projection K (native I)) s)
  (T : FiberLift (Total.projection K (native I)) t)
  (H : FiberLift (Total.projection K (native I)) (p ≪≫ s)) (h : p ≪≫ s = q ≪≫ t)
  (R : FiberLift (Total.projection K (native I)) p.symm)
  (U : FiberLift (Total.projection K (native I)) t.symm)
  (Z : (Total.projection K (native I)).Fiber b)

/-- 構成16.2a の二経路の比較。設定15.1 の完全な正方形に対する定理15.2 の
比較から任意の記録を運び、同定後に同じ診断比較が得られる。 -/
theorem mate_rows_compare {D L : Type w} [Finite D] [Finite L] {J : D → Type y}
    (k : ∀ s, J s → Slot (Q.obj (R.obj Z)).val)
    (rows : ∀ s, Entries k s) {W : L → Type x} {E : L → Type z}
    (expr : ∀ l, E l) (val : ∀ l, E l → ∀ s, Entries k s → W l)
    {B : Type*} (obs : ∀ s, Entries k s → B)
    {V : DeclarationContext (Q.obj (R.obj Z)).val.obj.lang.P}
    (C F : DeclarationCover V) [LinearOrder C.Index] [Finite C.Index]
    [LinearOrder F.Index] [Finite F.Index] {A : Type*} (g : B → A)
    (j : F.Index → C.Index) (hj : Monotone j) (sub : ∀ i, F.piece i ≤ C.piece (j i))
    (Λ : Type*) [CommRing Λ] :
    let e := mateTotal P Q S T H h R U Z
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
        (rowRefs k rows) j hj sub Λ) :=
  rows_compare (mateTotal P Q S T H h R U Z) k rows expr val obs C F g j hj sub Λ

end SHIGURE.Diagnostic.Refinement
