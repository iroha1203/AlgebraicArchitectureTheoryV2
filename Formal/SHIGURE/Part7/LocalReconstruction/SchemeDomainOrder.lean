import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsInclusion
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainMembership

/-! # Inclusion Laws from pointwise tests in the common tensor sheaf

## Implementation notes

Compare the two slots only after identifying their written input lists.
Local witnesses need not be chosen compatibly as part of the table.
Their existence suffices to annihilate the map to the cokernel, and
Theorem 10.3 then gives the desired inclusion. Conversely the resulting
factorization carries each witness into the second slot.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DomainLaws (At Clause arrow)

variable {X : Scheme.{u}} {σ : Signature.{u}} {ss : List σ.SortType}

/-- Read a section at precisely the listed input sorts of a Law. -/
def AtMember (A : Entries X σ) (d : At σ ss) (U : X.Opens)
    (x : (tensor A ss).val.obj (op U)) : Prop :=
  Member A d.val U ((eqToHom (congrArg (tensor A) d.property.symm)).app U x)

/-- The test on a Law uses the same section on both sides of the implication. -/
def TestsInclusion (A : Entries X σ) (c : Clause σ) : Prop :=
  ∀ U x, AtMember A c.2.1 U x → AtMember A c.2.2 U x

variable (A : Tables X σ)

/-- Identifying the written input list commutes with membership in the
designated submodule of Setting 10.1. -/
theorem atMember_iff (d : At σ ss) (U : X.Opens) (x : (tensor A.obj ss).val.obj (op U)) :
    AtMember A.obj d U x ↔ ∃ z, (arrow ((assembly X σ).obj A) d).app U z = x := by
  obtain ⟨d, rfl⟩ := d
  change Member A.obj d U x ↔ ∃ z, (SHIGURE.TensorDomains.inclusion
    ((assembly X σ).obj A) d ≫ 𝟙 _).app U z = x
  rw [Category.comp_id]
  exact member_iff A d U x

/-- Theorem 22.2a(1) for an inclusion between two slots in a common tensor.
The forward implication tests the quotient on each section of the source. -/
theorem testsInclusion_iff (c : Clause σ) :
    TestsInclusion A.obj c ↔ DomainLaws.Holds ((assembly X σ).obj A) c := by
  constructor
  · intro h
    apply (DomainLaws.holds_iff _ _).mpr
    apply Scheme.Modules.hom_ext
    intro U
    ext z
    let i := arrow ((assembly X σ).obj A) c.2.1
    let j := arrow ((assembly X σ).obj A) c.2.2
    obtain ⟨w, hw⟩ := (atMember_iff A c.2.2 U (i.app U z)).mp
      (h U _ ((atMember_iff A c.2.1 U _).mpr ⟨z, rfl⟩))
    change (cokernel.π j).app U (i.app U z) = 0
    rw [← hw]
    exact congrArg (fun m => m.app U w) (cokernel.condition j)
  · intro h U x hx
    obtain ⟨g, hg⟩ := (DomainLaws.holds_iff_factor _ _).mp h
    obtain ⟨z, rfl⟩ := (atMember_iff A c.2.1 U x).mp hx
    exact (atMember_iff A c.2.2 U _).mpr ⟨g.app U z, congrArg (fun m => m.app U z) hg⟩

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
