import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyFrames

/-! # Finite carriers after native assembly in Section 10.1 -/

namespace SHIGURE.FiniteCopy
open AlgebraicGeometry DeclarationContext DeclarationContext.Selected SheafBridge Inclusion.Native

universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} {S : Scheme.{u}}
  {K : DeclarationCover U} {A : LocalData S U}

/-- Each retained sort in the assembled model inherits the finite carrier of its chosen piece. -/
theorem modelAt_finite (D : CopyGlue.Frames K A)
    (fin : ∀ i (s : SortName (K.piece i)), Finite ((D.model i).obj.carrier s.val))
    (x : S) (s : SortName U) : Finite ((CopyGlue.modelAt D x).obj.carrier s.val) := by
  let F := CopyGlue.datum D x
  let i := K.index s.property
  have hi : Declaration.sort s.val ∈ (K.piece i).declarations := K.mem_index s.property
  change Finite ((matching K F).glueCarrier K s.val)
  rw [(matching K F).glueCarrier_eq_piece K i s.val hi]
  change Finite (selectedCarrier (K.piece i) (carrier K F) s.val)
  rw [selectedCarrier_kept _ hi, carrier_chosen K F s.val s.property]
  exact fin i ⟨s.val, hi⟩

end SHIGURE.FiniteCopy
