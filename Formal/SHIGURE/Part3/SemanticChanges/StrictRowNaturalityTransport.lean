import Formal.SHIGURE.Part3.SemanticChanges.TheorySemanticsAssembly

/-! # The whole naturality cell of a strict row change -/

universe cu cv iu iv u v
noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The constructed strict row change's naturality is the original Cat equality transport. -/
theorem TheoryRows.change_naturality_eqTransport
    {C : Type cu} [Category.{cv} C] {I : Type iu} [Category.{iv} I]
    (rows : TheoryRows.{cu,cv,iu,iv,u,v} C I)
    {R S : C} (b : R ⟶ S) {i l : LocallyDiscrete I} (f : i ⟶ l) :
    (rows.change b).naturality f = eqToIso (rows.square b f.as) := by
  rfl

end SHIGURE.SemanticChanges
