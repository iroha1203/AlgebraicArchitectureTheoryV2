import Formal.SHIGURE.Part5.Diagnostics.OrderedMate
import Formal.SHIGURE.Part5.Diagnostics.OrderedTupleCompare

/-!
# 構成16.2a　二経路の完全輸送で得る比較

## Implementation notes

設定15.1 の完全な正方形では定理15.2 の mate の成分に実現同型に対する同時移送の定理を適用できる。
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

/-- 構成16.2a の診断比較への定理15.2 の適用。一方の経路で得た実現の有限個の
原始記録を生成された比較で他方へ移すと、同定後に同じコチェイン写像を得る。 -/
theorem mate_compare (k : (Q.obj (R.obj Z)).val.obj.lang.P.signature.Quantity)
    (l : (Q.obj (R.obj Z)).val.obj.lang.P.laws.LawName)
    {Γ : List (Q.obj (R.obj Z)).val.obj.lang.P.signature.SortType}
    (φ : Formula (Q.obj (R.obj Z)).val.obj.lang.P.signature Γ)
    {J : Type w} [Finite J] (rows : J → Tuple (Q.obj (R.obj Z)).val k l φ)
    {V : DeclarationContext (Q.obj (R.obj Z)).val.obj.lang.P}
    (C F : DeclarationCover V) [LinearOrder C.Index] [Finite C.Index]
    [LinearOrder F.Index] [Finite F.Index] {A : Type*} (g : Base.Point (Q.obj (R.obj Z)).val.base → A)
    (j : F.Index → C.Index) (hj : Monotone j) (sub : ∀ i, F.piece i ≤ C.piece (j i))
    (Λ : Type*) [CommRing Λ] :
    let e := mateTotal P Q S T H h R U Z
    let n := voc e
    let q' := e.hom.map.lang.names.onQuantity k
    let l' := e.hom.map.lang.laws l
    let p' := e.hom.map.lang.names.formula φ
    let rows' := tupleEquiv e k l φ ∘ rows
    let back := (Base.pointEquiv ((Total.projection K (native I)).mapIso e)).symm
    letI : LinearOrder (moveCover n C).Index := inferInstanceAs (LinearOrder C.Index)
    letI : Finite (moveCover n C).Index := inferInstanceAs (Finite C.Index)
    letI : LinearOrder (moveCover n F).Index := inferInstanceAs (LinearOrder F.Index)
    letI : Finite (moveCover n F).Index := inferInstanceAs (Finite F.Index)
    HEq (comparePair (tupleData q' l' p' rows')
      (fun s => back (Native.observe (U.obj (S.obj Z)).val q' (rows' s).2.1))
      g (moveCover n C) (moveCover n F) (tupleRefs q' l' p' ∘ rows')
      j hj (fun i _ h => sub i h) Λ)
      (comparePair (tupleData k l φ rows)
        (fun s => Native.observe (Q.obj (R.obj Z)).val k (rows s).2.1) g C F
        (tupleRefs k l φ ∘ rows) j hj sub Λ) :=
  tuple_compare (mateTotal P Q S T H h R U Z) k l φ rows C F g j hj sub Λ

end SHIGURE.Diagnostic.Refinement
