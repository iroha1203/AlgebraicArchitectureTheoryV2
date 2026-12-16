import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalInput
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalUnit

/-! # Combining supported tests with scalar unit requirements in Definition 10.7

## Implementation notes

Restrict the specified sections to the same coefficient charts.
No assumption about the algebra of sections being a faithfully
flat algebra over the global ring is required.
-/

noncomputable section
namespace SHIGURE.RealizedLocal
open CategoryTheory ConstrainedChanges EvaluatedDescent PrimitiveLocal Reconstruction
universe u v w t i j m n s r
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]
open AlgebraicGeometry
namespace Input
variable (D : Input J A B) {S : Scheme.{s}} {ι : Type m} {X : ι → Scheme.{s}}
  (f : ∀ i, X i ⟶ S) (cover : ∀ x : S, ∃ i, ∃ y : X i, f i y = x)
  {Λ : J → Type n} (g : ∀ j, Λ j → Γ(S, ⊤))

/-- Add a family of scalar unit tests to each vertex condition. -/
def units : Input J A B where
  R := D.R
  equiv := D.equiv
  UC := D.UC
  CU := D.CU
  P j M := D.P j M ∧ ∀ a, IsUnit (g j a)
  Q j M := D.Q j M ∧ ∀ a i, IsUnit ((f i).appTop (g j a))
  detect j M := and_congr (D.detect j M) (forall_congr' fun a => unit_iff f cover (g j a))
  stable j {_ _} e h := ⟨D.stable j e h.1, h.2⟩

omit [Category J] in
/-- Unit tests keep the two chosen reconstructions and their exchange. -/
theorem units_xi : (D.units f cover g).xi = D.xi := rfl

/-- The same locality theorem now includes the primitive unit conditions. -/
theorem units_local (H : Tests J) :
    Local (DiagramDescent.diagrams J D.R) (accepts H (D.units f cover g).P)
      (accepts H (D.units f cover g).Q) :=
  (D.units f cover g).records H

end Input
end SHIGURE.RealizedLocal
