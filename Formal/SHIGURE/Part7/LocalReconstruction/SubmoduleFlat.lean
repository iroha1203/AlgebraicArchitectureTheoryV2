import Formal.SHIGURE.Part7.LocalReconstruction.PartialChange
import Formal.SHIGURE.Part4.DoubleDescent.LocalFlatData

/-! # Permitted coefficient changes for inclusion tables

## Implementation notes

Part 4 proves the preservation of injectivity by a single flat map and
by arbitrary maps for a specified retraction. The retraction here can be
chosen for the proof, and is forgotten again for the changed table.
The two arguments do not require a finite generating family.
-/

universe u

namespace SHIGURE.Reconstruction.DomainTables

open TensorRealization
open scoped TensorProduct

noncomputable section

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (S : Type u) [CommRing S] [Algebra R S]
  {X : Type u} [AddCommGroup X] [Module S X]

/-- Extend a map into the domain to the actual image module in the chosen
ambient presentation. If `p` is a left inverse of the original inclusion, this
map is a left inverse of the new inclusion, as used in `Split.change`. -/
def retract (D : DomainTables R M) (e : S ⊗[R] M ≃ₗ[S] X) (h : D.Admits S)
    (p : M →ₗ[R] D.native) : X →ₗ[S] (D.change S e).native :=
  (D.domainEquiv S e h).toLinearMap.comp ((p.baseChange S).comp e.symm.toLinearMap)

variable {D : DomainTables R M}

/-- Setting 10.1 permits a flat coefficient map for any original inclusion. -/
theorem admits_flat [Module.Flat R S] (D : DomainTables R M) : D.Admits S :=
  LocalFlat.flat S D.native.subtype Subtype.val_injective

/-- A split inclusion works for every ring homomorphism. -/
theorem Split.admits (h : D.Split) : D.Admits S := by
  obtain ⟨p, hp⟩ := h
  exact (LocalFlat.split S D.native.subtype p hp).2

/-- The same condition holds at every map in the universally injective mode of Part 2. -/
theorem universal_iff (D : DomainTables R M) :
    UniversallyInjective D.native.subtype ↔
      ∀ (T : Type u) [CommRing T] [Algebra R T], D.Admits T :=
  Iff.rfl

/-- An extension along a split inclusion remains split in the coordinates
used by the new ambient table. In particular arbitrary further maps are allowed. -/
theorem Split.change (h : D.Split) (e : S ⊗[R] M ≃ₗ[S] X) : (D.change S e).Split := by
  have a := h.admits S
  obtain ⟨p, hp⟩ := h
  refine ⟨D.retract S e a p, ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (D.domainEquiv S e a).surjective x
  change D.domainEquiv S e a (p.baseChange S (e.symm (e (D.native.subtype.baseChange S z)))) =
    D.domainEquiv S e a z
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (D.domainEquiv S e a) (DFunLike.congr_fun
    (LocalFlat.split S D.native.subtype p hp).1 z)

/-- Changing along the identity always gives an admissible comparison. -/
theorem admits_unit (D : DomainTables R M) : D.Admits R := by
  intro x y h
  apply (scalarUnit (k := R) (M := D.native)).injective
  apply Subtype.ext
  have a := DFunLike.congr_fun (scalarUnit_natural D.native.subtype) x
  have b := DFunLike.congr_fun (scalarUnit_natural D.native.subtype) y
  exact a.symm.trans ((congrArg scalarUnit h).trans b)

end

end SHIGURE.Reconstruction.DomainTables
