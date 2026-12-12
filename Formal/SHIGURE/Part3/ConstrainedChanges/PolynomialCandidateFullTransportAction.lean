import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFullTransport

/-! # Reading specified maps through the coherence construction

## Implementation notes

Read the single-arrow map before expanding any particular
coherence data or chart operations in Theorem 8.6.
-/

universe b h v u w z
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

variable {C : Type b} [Category.{h} C]

/-- Theorem 8.6. Coherent lifting retains the requested action
on every morphism of the coefficient base. -/
theorem fullTransport_map (G : Pseudofunctor (LocallyDiscrete C) Cat.{v,u}) (D : C → Cat.{w,z})
    (app : ∀ a, D a ⥤ G.obj ⟨a⟩) (full : ∀ a, (app a).FullyFaithful)
    (map : ∀ {a b : C}, (a ⟶ b) → D a ⥤ D b)
    (naturality : ∀ {a b : C} (f : a ⟶ b),
      map f ⋙ app b ≅ app a ⋙ (G.map f.toLoc).toFunctor) {a b : C} (f : a ⟶ b) :
    ((FaithfulTransport.ofFullyFaithful G D app full map naturality).family.map f.toLoc).toFunctor =
      map f := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
