import Formal.SHIGURE.Part4.Ariadne.ListingBasis
import Formal.SHIGURE.Part4.Ariadne.ListingObjects
import Formal.SHIGURE.Part4.Ariadne.EliminateBasis
import Formal.SHIGURE.Part4.Ariadne.BlocksExample

/-! # Listing all solutions on the two actual loop supports -/

namespace SHIGURE.Ariadne.ReferenceExample
open CellExample Eliminate Effective Module Listing
universe u
variable (k : Type u) [Field k] [DecidableEq k] [Fintype k]
  {n m l : ℕ}
  (b : Basis (Fin n) k (Partition.Private k mixed ∅ boundary (selection (Multiplicative k))))
  (c : Basis (Fin m) k (Space.C2 k mixed.P boundary (selection (Multiplicative k))))
  (d : Basis (Fin l) k (Partition.Public k mixed ∅ boundary (selection (Multiplicative k))))

/-- Theorem 11.7, step 5. List the two supports using the finite field
and the supplied bases. Decoding the coordinate enumeration gives
exactly the direct solutions on both original loop names. -/
theorem loop_list :
    letI := ofBasis b
    letI := ofBasis d
    let A := loopSystem k
    let T := prepare A (List.ofFn b) (List.ofFn c.coord)
    (reduced A T (List.ofFn c.coord)).map (Listing.swap A T).symm.toEmbedding =
      direct A (List.ofFn c.coord) := by
  letI := ofBasis b
  letI := ofBasis d
  have hb := Eliminate.spans (k := k)
    (X := Partition.Private k mixed ∅ boundary (selection (Multiplicative k))) b
  have hc := Eliminate.separates (k := k)
    (Y := Space.C2 k mixed.P boundary (selection (Multiplicative k))) c
  exact map_reduced (loopSystem k) (List.ofFn b) (List.ofFn c.coord) hb hc

end SHIGURE.Ariadne.ReferenceExample
