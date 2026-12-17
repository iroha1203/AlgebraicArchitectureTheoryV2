import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionLocal

/-! # Recovering both kernel inclusions and surjectivity on the entire diagram -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite Cech
universe i u w t r s a b
variable {I : Type i} [LinearOrder I] {X : Type u} {U : I → Set X}
variable {P : Presentation.{u,u,w} (Region U)} {E : Equations.{u,u,w,t,r,s} (Region U)}
variable {L : Reading P E} {D : Actions.{u,u,w,t,r,s,a,b} L}

namespace LocalData
variable (B : LocalData D)
include B

/-- A specified state restricts to a witness even on an empty intersection. -/
theorem killed (A : (Region U)ᵒᵖ) : P.rel A ≤ (L.extend A).ker :=
  D.relation A (Classical.choice (B.occupied A.unop))

/-- On the empty intersection every word already represents zero. -/
theorem contained (A : (Region U)ᵒᵖ) : (L.extend A).ker ≤ P.rel A := by
  rcases Set.eq_empty_or_nonempty A.unop.val with h | h
  · letI := B.emptySem A.unop h
    exact fun g _ => (P.project_zero A g).mp (Subsingleton.elim _ _)
  · exact B.complete _ h

/-- The exact subgroup of relations, recovered from the two independent constructions. -/
theorem kernel (A : (Region U)ᵒᵖ) : (L.extend A).ker = P.rel A :=
  le_antisymm (B.contained A) (B.killed A)

/-- The zero word suffices on the empty intersection. -/
theorem onto (A : (Region U)ᵒᵖ) : Function.Surjective (L.extend A) := by
  rcases Set.eq_empty_or_nonempty A.unop.val with h | h
  · letI := B.emptyEq A.unop h
    exact fun _ => ⟨0,Subsingleton.elim _ _⟩
  · exact B.covers _ h

attribute [local instance] Actions.words in
/-- All stabilizers in the diagram are the given relation subgroups. -/
theorem fixes (A : (Region U)ᵒᵖ) (g : P.Word A) (x : D.X.obj A) :
    g +ᵥ x = x ↔ g ∈ P.rel A :=
  D.stabilizer A (B.contained A) g x

end LocalData

end SHIGURE.Saga
