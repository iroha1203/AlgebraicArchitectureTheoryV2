import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralOrder
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentStageTest

/-! # Failure of inclusion for separate fragments in Setting 13.1 -/

noncomputable section
namespace SHIGURE.Fragments.General
universe u v w t r z
open CategoryTheory Chapter3.OmittedLaw
namespace Test

/-- No filtered shape on the two isolated operation fragments can
respect declaration inclusion. Both symbols need a common later piece. -/
theorem no_inclusions [Category.{z} primitiveCover.Index] [IsFiltered primitiveCover.Index] :
    ¬ Inclusions primitiveCover := by
  intro h
  letI := reach primitiveCover.Index
  exact Fragments.Test.separate (directed h)

end Test

end SHIGURE.Fragments.General
