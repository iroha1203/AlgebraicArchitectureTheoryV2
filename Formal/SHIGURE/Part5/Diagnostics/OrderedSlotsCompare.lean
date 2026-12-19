import Formal.SHIGURE.Part5.Diagnostics.OrderedSlotsExample
import Formal.SHIGURE.Part5.Diagnostics.OrderedRowLaw
import Formal.SHIGURE.Part5.Diagnostics.OrderedRowsCompare

/-!
# 構成16.2a　量を指定しない二段階細分の移送

## Implementation notes

関係を満たす代入と Law の入力を記録し、前件だけを読む。移動先の同じ前件をその実現で評価し直す。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

namespace Concrete

/-- 構成16.2a の実例で前件を評価する位置。 -/
def pos (_ : Unit) (_ : Bool) := true

/-- 構成16.2a の実例で一つだけある Law を指定する。 -/
def lawAt (_ : Unit) (_ : Bool) : record.obj.lang.P.laws.LawName := ()

/-- 構成16.2a の実例で指定した位置に Law の入力がある。 -/
theorem slot_pos (i : Unit) (s : Bool) : slots s (pos i s) = .law (lawAt i s) := rfl

/-- 構成16.2a の移動後の前件の評価を比較で使う引き戻しと同定する。 -/
theorem samples_law :
    let e := (Native.canonical record (Rename.iso origin Rename.Pair.swap)).lift
    movedLaw e slots pos lawAt slot_pos =
      fun i side => moveRead e slots (rowLaw slots pos lawAt slot_pos i side) :=
  movedLaw_eq _ _ _ _ _

/-- 構成16.2a の二値の実例。量を読まずに関係の割当と前件を用いて比較する。
原始観測は行自身を取り、粗側で忘れる。係数は定義16.1 の任意の可換環。 -/
theorem samples_compare {Y : Total (fun _ : Empty => ℤ) (native Empty)} (e : record ≅ Y)
    (Λ : Type*) [CommRing Λ] :
    let n := voc e
    let ks := moveSlots e slots
    let ys := moveRows e slots samples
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
    HEq (comparePair (rowData ks ys (fun _ : Unit => LawSide.input)
        (fun i side => moveRead e slots (rowLaw slots pos lawAt slot_pos i side)))
      (fun s => moveRead e slots (fun t v => (⟨t,v⟩ : Σ b, Entries slots b)) s (ys s)) (fun _ => ())
      (moveCover n coarse) (moveCover n fine) (rowRefs ks ys)
      a monotone_const (fun i d h => @sub i (declaration n.inv d) h) Λ)
      (comparePair (rowData slots samples (fun _ : Unit => LawSide.input) (rowLaw slots pos lawAt slot_pos))
        (fun s => (⟨s, samples s⟩ : Σ b, Entries slots b)) (fun _ => ())
        coarse fine (rowRefs slots samples) a monotone_const sub Λ) := by
  letI : LinearOrder fine.Index := inferInstanceAs (LinearOrder Bool)
  letI : Finite fine.Index := inferInstanceAs (Finite Bool)
  letI : LinearOrder coarse.Index := inferInstanceAs (LinearOrder PUnit)
  letI : Finite coarse.Index := inferInstanceAs (Finite PUnit.{1})
  exact rows_compare e slots samples (fun _ : Unit => LawSide.input) (rowLaw slots pos lawAt slot_pos)
    (fun s v => (⟨s,v⟩ : Σ b, Entries slots b)) coarse fine (fun _ => ())
    (fun _ => PUnit.unit) monotone_const (fun _ => Set.subset_univ _) Λ

end Concrete

end SHIGURE.Diagnostic.Refinement
