import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusion
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainComparison

/-! # Scalar change of the inclusion Laws in Theorem 22.2a(1)

## Implementation notes

Each clause of Setting 10.1 compares submodules in a common input tensor.
The identity on that tensor carries the smaller submodule into the larger
one. Transporting this identity in the same coordinates on both sides
proves inclusion of the images, even when tensoring loses injectivity.
The partial graphs themselves use `Allows`, supplied by `Extension.flat`
in Setting 10.1 or by `Split.keeps` in Theorem 22.2a(1).
-/

universe u

namespace SHIGURE.Reconstruction.TensorDomains.Inclusions

open TensorRealization TensorDomainStructure Extension
open scoped TensorProduct

variable {R : Type u} [CommRing R] {σ : Signature.{u}}
  (S : Type u) [CommRing S] [Algebra R S] {A : Diagrams R σ} {c : DomainLaws.Clause σ}

/-- For either presentation in Theorem 22.2a(1), the common input equivalence
transports the identity comparison of two ordered membership tables. -/
private theorem change_le {M X : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module S X] (e : S ⊗[R] M ≃ₗ[S] X)
    {P Q : Submodule R M} (h : P ≤ Q) :
    ((DomainTables.read P).change S e).native ≤ ((DomainTables.read Q).change S e).native := by
  have sends : (DomainTables.read P).Sends (DomainTables.read Q) LinearMap.id :=
    fun _ hx => h hx
  have changed := sends.change S e e
  rw [DomainTables.transport_id] at changed
  exact fun x hx => changed x hx

/-- For either kind of declaration, the clause input list determines the
tensor coordinates of its scalar image in the changed diagram. -/
private theorem declared_change (a : Allows S A) {ss : List σ.SortType} (d : DomainLaws.At σ ss) :
    declared (Extension.change S A a) d =
      ((DomainTables.read (declared A d)).change S
        (inputTensorBaseChange R A.carrier S ss)).native := by
  obtain ⟨d, rfl⟩ := d
  cases d <;> rfl

/-- The generator quotient of Theorem 22.2a(1) likewise uses one input
equivalence for relations and partial domains with the same input list. -/
private theorem declared_presented (a : Allows S A) {ss : List σ.SortType}
    (d : DomainLaws.At σ ss) :
    declared (Extension.presented S A a) d =
      ((DomainTables.read (declared A d)).change S (presentedInput S A ss)).native := by
  obtain ⟨d, rfl⟩ := d
  cases d <;> rfl

/-- Scalar extension preserves each inclusion Law of Setting 10.1 when the
partial domain inclusions stay injective at the given coefficient map. -/
theorem Holds.change (h : Holds A c) (a : Allows S A) :
    Holds (Extension.change S A a) c := by
  rw [holds_iff, declared_change, declared_change]
  exact change_le S (inputTensorBaseChange R A.carrier S c.1) ((holds_iff A c).mp h)

/-- The generator presentation of Theorem 22.2a(1) preserves the same Law
under the single coefficient map admitted by the partial domains. -/
theorem Holds.presented (h : Holds A c) (a : Allows S A) :
    Holds (Extension.presented S A a) c := by
  rw [holds_iff, declared_presented, declared_presented]
  exact change_le S (presentedInput S A c.1) ((holds_iff A c).mp h)

end SHIGURE.Reconstruction.TensorDomains.Inclusions
