import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsExample
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainExtension

/-! # The graph test excludes a carrier map even on a full domain

## Implementation notes

Use the nonzero partial constant on Spec ℤ. All input submodules are
the tensor unit and no other operation or quantity obstructs the zero
map of the carrier. On the nullary input the map is forced to be the
identity. The nonzero value therefore excludes this carrier map. The
identity endomorphism and the noninvertible collapse to another model
both pass the forward tests.
-/

noncomputable section

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.TensorMono.Example (line nonzero)
open SHIGURE.TensorDomains (LinearArrow original value)
open SHIGURE.TensorDomains.Example (sig full full_inclusion read_value collapse)

/-- A legitimate zero endomorphism of the original total structure. -/
def zeroCarrier : original (full (𝟙 line)).obj ⟶ original (full (𝟙 line)).obj :=
  ObjectProperty.homMk {
    onSort := fun _ => (0 : line ⟶ line)
    preservesTotal := fun t => nomatch t
    preservesQuantity := fun q => nomatch q }

/-- No auxiliary map can repair the failed value equation. -/
theorem no_extension :
    ¬ ∃ f : LinearArrow (full (𝟙 line)) (full (𝟙 line)), f.base = zeroCarrier := by
  rintro ⟨f, hf⟩
  have e := f.comm (.inr ())
  rw [full_inclusion] at e
  change f.onDomain (.inr ()) ≫ 𝟙 line = 𝟙 line ≫ 𝟙 line at e
  have ed : f.onDomain (.inr ()) = 𝟙 line := (cancel_mono (𝟙 line)).mp e
  have p : value (full (𝟙 line)).obj () = 𝟙 line := read_value
  have m := f.preserves ()
  rw [ed, p, hf] at m
  exact nonzero ((Category.id_comp _).symm.trans (m.trans (Category.id_comp _)))

/-- The same table admits the identity on the original carrier but
rejects at least one other genuine map of total structures. -/
theorem forward_test :
    let A := (reading _ sig).obj (full (𝟙 line))
    Preserves (A := A) (B := A) (𝟙 _) ∧ ∃ f : CarrierMap A A, ¬ Preserves f := by
  intro A
  refine ⟨(preserves_iff _).mpr ⟨linearEquiv A A (𝟙 A), ?_⟩, ?_⟩
  · apply ObjectProperty.hom_ext
    apply RealizationFamilies.SchemeTensorStructure.Hom.ext
    intro s
    rw [linearEquiv_onSort]
    exact (ModuleSheaf.assembly _).map_id _
  · simp only [preserves_iff]
    have e : (assembly _ sig).obj A = full (𝟙 line) := Functor.congr_obj (reading_assembly _ sig) _
    change ∃ f : original ((assembly _ sig).obj A).obj ⟶ original ((assembly _ sig).obj A).obj,
      ¬ ∃ g : LinearArrow ((assembly _ sig).obj A) ((assembly _ sig).obj A), g.base = f
    rw [e]
    exact ⟨zeroCarrier, no_extension⟩

/-- The comparison collapsing the nonzero value into a different target
still passes the local test, without an inverse map. -/
theorem collapse_preserves :
    let f := (reading _ sig).map (SHIGURE.TensorDomains.extend collapse)
    Preserves (linearEquiv _ _ f).base := by
  intro f
  exact (preserves_iff _).mpr ⟨linearEquiv _ _ f, rfl⟩

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example
