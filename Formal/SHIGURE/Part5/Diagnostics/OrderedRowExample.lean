import Formal.SHIGURE.Part5.Diagnostics.OrderedTupleExample

/-!
# 構成16.2a　二値の記録から作る比較と名前の交換

## Implementation notes

入力名を交換しても記録の位置は保ち、移送先の記録から Law 評価と宣言支持を計算する。
両側の複体の型がそれぞれの reading の像に依存するため、比較写像の一致を `HEq` で述べる。
-/

open SHIGURE.Transport SHIGURE.Transport.Exact

namespace SHIGURE.Diagnostic.Refinement.Concrete

/-- 構成16.2a の `tuple_compare` の適用例。定義16.1 の診断係数環を任意に取る。
構成14.4 の完全対応は `Rename.Pair.swap` から作る。細分の弱単調性は定値写像、
被覆元の包含は粗い被覆の唯一の元が全体であることから従う。 -/
theorem row_compare_swap (Λ : Type*) [CommRing Λ] :
    let t := Native.canonical record (Rename.iso origin Rename.Pair.swap)
    let e := t.lift
    let n := voc e
    let q' := e.hom.map.lang.names.onQuantity ()
    let l' := e.hom.map.lang.laws ()
    let p' := e.hom.map.lang.names.formula test
    let rows' := tupleEquiv e () () test ∘ row
    let back := (Base.pointEquiv ((Total.projection _ _).mapIso e)).symm
    letI : LinearOrder fine.Index := inferInstanceAs (LinearOrder Bool)
    letI : Finite fine.Index := inferInstanceAs (Finite Bool)
    letI : LinearOrder coarse.Index := inferInstanceAs (LinearOrder PUnit)
    letI : Finite coarse.Index := inferInstanceAs (Finite PUnit.{1})
    letI : LinearOrder (moveCover n coarse).Index := inferInstanceAs (LinearOrder coarse.Index)
    letI : Finite (moveCover n coarse).Index := inferInstanceAs (Finite coarse.Index)
    letI : LinearOrder (moveCover n fine).Index := inferInstanceAs (LinearOrder fine.Index)
    letI : Finite (moveCover n fine).Index := inferInstanceAs (Finite fine.Index)
    let a : fine.Index → coarse.Index := fun _ => PUnit.unit
    let sub : ∀ i, fine.piece i ≤ coarse.piece (a i) := fun _ => Set.subset_univ _
    HEq (comparePair (tupleData (X := t.target) q' l' p' rows')
        (fun b => back (Native.observe t.target q' (rows' b).2.1)) (fun _ => ())
        (moveCover n coarse) (moveCover n fine) (tupleRefs (X := t.target) q' l' p' ∘ rows')
        a monotone_const (fun i d h => @sub i (declaration n.inv d) h) Λ)
      (comparePair (tupleData (X := record) () () test row) rawValue (fun _ => ())
        coarse fine (tupleRefs (X := record) () () test ∘ row) a monotone_const sub Λ) := by
  intro t e
  letI : LinearOrder fine.Index := inferInstanceAs (LinearOrder Bool)
  letI : Finite fine.Index := inferInstanceAs (Finite Bool)
  letI : LinearOrder coarse.Index := inferInstanceAs (LinearOrder PUnit)
  letI : Finite coarse.Index := inferInstanceAs (Finite PUnit.{1})
  exact tuple_compare e () () test row coarse fine (fun _ => ()) (fun _ => PUnit.unit)
    monotone_const (fun _ => Set.subset_univ _) Λ

end SHIGURE.Diagnostic.Refinement.Concrete
