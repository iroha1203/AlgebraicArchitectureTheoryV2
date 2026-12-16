import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsSupports
import Formal.SHIGURE.Part4.DoubleDescent.PolySupportScalar

/-! # Two independent failures of polynomial Laws in Theorem 10.6 -/

noncomputable section
namespace SHIGURE.PolySupport.Example
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext PolyBridge PolyDecl.Example SheafPolynomialBasicExamples
universe u v w t a b' d
variable (C : FppfCover.{0,v} base) (K : DeclarationCover (closure names))

/-- Test the same prescribed state line on each cell of Definition 10.4. -/
def everyCell (L : Written ℤ presentation) : Prop :=
  ∀ i a, satisfies (fun _ => 1) zeroBounds ((C.f a).appTop.hom.comp coeff)
    (fun _ : Unit => L) (K.piece i) ((reduct (K.subset i) model).pullback (C.f a))

/-- On this single-sort support every declaration cover has a piece
containing the whole support. Recover the original Law at the state line. -/
private theorem test (L : Written ℤ presentation) (e : L.refs = names) :
    everyCell C K L ↔
      satisfies (fun _ => 1) zeroBounds coeff (fun _ : Unit => L) (closure names) model := by
  apply Iff.symm
  apply satisfies_iff_cells C coeff (fun _ : Unit => L) K _ model
  intro _
  change ∃ i, L.refs ⊆ (K.piece i).declarations
  rw [e]
  have keep : Declaration.sort (P := presentation) .state ∈ (closure names).declarations :=
    subset_closure _ (Set.mem_singleton _)
  exact ⟨K.index keep, Set.singleton_subset_iff.mpr (K.mem_index keep)⟩

/-- On arbitrary covers the reflexive equality and unit scalar pass together.
Independent variables break the first equality, and zero breaks the second. -/
theorem cell_contrast :
    everyCell C K (written true) ∧ ¬ everyCell C K (written false) ∧
      ¬ everyCell C K (withScalar 0) := by
  rw [test C K (written true) rfl, test C K (written false) rfl, test C K (withScalar 0) rfl]
  simp only [satisfies_iff, DeclFields.accepts]
  refine ⟨fun _ _ => (test_whole _ _ coeff (written true) model).mpr contrast.1,
    fun h => contrast.2 ((test_whole _ _ coeff (written false) model).mp (h () le_rfl)),
    fun h => scalar_contrast.2 ((test_whole _ _ coeff (withScalar 0) model).mp (h () le_rfl))⟩

end SHIGURE.PolySupport.Example
