import Formal.SHIGURE.Part4.Ariadne.EffectiveCorrespondence
import Formal.SHIGURE.Part4.Ariadne.EliminateBasis
import Formal.SHIGURE.Part4.Ariadne.BlocksExample

/-! # Finite recovery and reidentification on an actual two-loop region -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CellExample Eliminate Effective Module
universe u
variable (k : Type u) [Field k] [DecidableEq k]
  {n m l : ℕ}
  (b : Basis (Fin n) k (Partition.Private k mixed ∅ boundary (selection (Multiplicative k))))
  (c : Basis (Fin m) k (Space.C2 k mixed.P boundary (selection (Multiplicative k))))
  (d : Basis (Fin l) k (Partition.Public k mixed ∅ boundary (selection (Multiplicative k))))

/-- Theorem 11.7, step 5. The primitive and coordinate tests correspond
on the two-loop system, for arbitrary private and face bases. -/
theorem loop_primitive :
    let A := loopSystem k
    let T := prepare A (List.ofFn b) (List.ofFn c.coord)
    ∀ p, primitive A (List.ofFn c.coord) p = true ↔
      valid A T (List.ofFn c.coord) (encode A T p) = true := by
  have hb := Eliminate.spans (k := k)
    (X := Partition.Private k mixed ∅ boundary (selection (Multiplicative k))) b
  have hc := Eliminate.separates (k := k)
    (Y := Space.C2 k mixed.P boundary (selection (Multiplicative k))) c
  exact primitive_encode (loopSystem k) (List.ofFn b) (List.ofFn c.coord) hb hc

/-- Theorem 11.7, step 5. All vertex labels on these loops are checked
with the same transformation. The two support bases supply the tests. -/
theorem loop_reident :
    let A := loopSystem k
    let T := prepare A (List.ofFn b) (List.ofFn c.coord)
    ∀ p q v, reident A T (List.ofFn b.coord) (List.ofFn d.coord) p q v = true ↔
      Effective.arrow A (List.ofFn b.coord) (List.ofFn d.coord) (decode A T p) (decode A T q) v = true := by
  have hb := Eliminate.separates (k := k)
    (Y := Partition.Private k mixed ∅ boundary (selection (Multiplicative k))) b
  have hd := Eliminate.separates (k := k)
    (Y := Partition.Public k mixed ∅ boundary (selection (Multiplicative k))) d
  exact reident_decode (loopSystem k) (prepare (loopSystem k) (List.ofFn b) (List.ofFn c.coord))
    (List.ofFn b.coord) (List.ofFn d.coord) hb hd

end SHIGURE.Ariadne.ReferenceExample
