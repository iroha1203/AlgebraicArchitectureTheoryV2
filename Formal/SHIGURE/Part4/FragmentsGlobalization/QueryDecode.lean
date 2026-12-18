import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryInput

/-! # Recovering the ordinary structure from exhaustive records in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {X : sig.SortType → Type u}

/-- Decode the answer at each tuple, using only its own domain proof. -/
def decode (a : Table (sig := sig) X) : Structure sig where
  carrier := X
  total f xs := a (.total f xs)
  relation r := {xs | (a (.relation r xs)).down}
  partialDomain p := {xs | (a (.partialOp p xs)).Dom}
  partialValue p xs := (a (.partialOp p xs.val)).get xs.property
  quantity q xs := a (.quantity q xs)

/-- No entry of the exhaustive table is lost. -/
theorem read_decode (a : Table (sig := sig) X) : read (decode a) = a := by
  funext i
  cases i <;> rfl

/-- No choice remains in the recovered structure, including the domain
of a partial operation. -/
theorem decode_read (A : Structure sig) : decode (read A) = A := rfl

end SHIGURE.Queries
