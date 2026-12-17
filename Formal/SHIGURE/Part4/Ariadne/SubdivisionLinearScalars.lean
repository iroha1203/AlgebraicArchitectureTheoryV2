import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorBijective

/-! # The middle vector space of Theorem 11.12

## Implementation notes

Transport the field action across the first additive isomorphism.
This keeps the given additive structure of the new projection kernel
and the old scalar actions on the nose. A scoped instance limits the
choice to the subdivision comparison.
 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]

/-- The first factor identifies its source kernel with the
actual middle kernel of the factorization. -/
def leftEquiv : R.A e.1 ≃+ F.Mid :=
  AddEquiv.ofBijective F.rhoLeft (by
    apply (edge_bijective_iff F.selection (first e)).mpr
    have aux : ∀ (f : X e.1 ⟶ F.middle) (hf : Strong p f), f = F.left →
        Function.Bijective (Strong.transport hf) := by
      rintro _ _ rfl
      exact F.bijLeft
    exact aux _ _ F.base_first)

/-- Equip only the inserted vertex with the transported action. -/
scoped instance scalars : ∀ x, Module k (F.selection.A x)
  | .old x => (inferInstance : Module k (R.A x))
  | .mid => F.leftEquiv.symm.module k

/-- The middle kernel has the same linear coordinates as the source. -/
def middleLine : F.Mid ≃ₗ[k] R.A e.1 :=
  { F.leftEquiv.symm with map_smul' := fun r a =>
      F.leftEquiv.symm.apply_symm_apply (r • F.leftEquiv.symm a) }

/-- No extra finite-dimensionality hypothesis is required at the
inserted vertex when applying Theorem 11.7. -/
theorem finite [∀ x, FiniteDimensional k (R.A x)] (x : Node e) :
    FiniteDimensional k (F.selection.A x) := by
  cases x with
  | old v => exact (inferInstance : FiniteDimensional k (R.A v))
  | mid => exact (F.middleLine k).symm.finiteDimensional

end Factor

end SHIGURE.Ariadne.Subdivision
