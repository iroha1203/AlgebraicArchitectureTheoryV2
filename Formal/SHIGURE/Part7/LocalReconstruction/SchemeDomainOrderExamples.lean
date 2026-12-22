import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsExample
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainLaws

/-! # A proper inclusion and the failure of the opposite graph test

## Implementation notes

Use the actual full relation and zero domain of Part 4 on Spec ℤ.
Both declarations are nullary, so a single input can be offered to
both tests. The strict inclusion produces a section witnessing a
failed implication. On the same open the zero input has a value.
-/

noncomputable section

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example

open AlgebraicGeometry CategoryTheory Opposite RealizationFamilies TensorRealization
open SHIGURE.TensorDomains.Example (sig)
open DomainLaws.Example (model partialDomain relation contrast)

/-- The full relation and empty-support submodule in one local reading. -/
def localModel : Tables (Spec (CommRingCat.of ℤ)) sig := (reading _ sig).obj model

/-- The local tables recover the two different truth values in Part 4. -/
theorem inclusion_test :
    TestsInclusion localModel.obj ⟨[], partialDomain, relation⟩ ∧
    ¬ TestsInclusion localModel.obj ⟨[], relation, partialDomain⟩ := by
  have e : (assembly _ sig).obj localModel = model :=
    Functor.congr_obj (reading_assembly _ sig) model
  rw [testsInclusion_iff, testsInclusion_iff, e]
  exact contrast

/-- On some open a section belongs to the relation but is outside the
partial domain. The graph has no value there and a unique value at zero. -/
theorem graph_test :
    ∃ U, ∃ x : (tensor localModel.obj []).val.obj (op U),
      AtMember localModel.obj relation U x ∧ ¬ AtMember localModel.obj partialDomain U x ∧
      Member localModel.obj (.inl ()) U x ∧ ¬ Member localModel.obj (.inr ()) U x ∧
      (¬ ∃ y, Graph localModel.obj () U x y) ∧
      (∃! y, Graph localModel.obj () U 0 y) := by
  have hn := inclusion_test.2
  change ¬ ∀ U x, AtMember localModel.obj relation U x → AtMember localModel.obj partialDomain U x at hn
  push Not at hn
  obtain ⟨U, x, hx, he⟩ := hn
  refine ⟨U, x, hx, he, hx, he, ?_, (domain_iff localModel () U _).mp ?_⟩
  · rintro ⟨_, z, hz, _⟩
    exact he ⟨z, hz⟩
  · exact ⟨0, (map_zero _).trans (map_zero _).symm⟩

/-- Require one tensor equation over the same coefficients as the slots.
Changing its right hand side tests the equation independently of inclusion. -/
def oneLaw (rhs : TensorExpression ℤ (SHIGURE.TensorDomains.expanded sig) .unit .unit) :
    AffineLawPresentation ℤ (SHIGURE.TensorDomains.expanded sig) where
  tensorIndex := Unit
  tensorLaw _ := ⟨.unit, .unit, .id _, rhs⟩
  polynomialIndex := Empty
  inputs := Empty.elim
  output := Empty.elim
  polynomialLaw i := nomatch i

/-- Neither the equation nor the direction of the inclusion can be dropped.
The two negative tests change just one Law on the same local diagram. -/
theorem conditions_test :
    let b := 𝟙 (Spec (CommRingCat.of ℤ))
    let L := fun _ : Unit => (⟨[], partialDomain, relation⟩ : DomainLaws.Clause sig)
    conditions (oneLaw (.id _)) L b localModel ∧
    ¬ conditions (oneLaw (.id _)) (fun _ : Unit => ⟨[], relation, partialDomain⟩) b localModel ∧
    ¬ conditions (oneLaw (.zero _ _)) L b localModel := by
  intro b L
  refine ⟨⟨?_, fun _ => inclusion_test.1⟩, fun h => inclusion_test.2 (h.2 ()), ?_⟩
  · exact fun U => ⟨fun _ => TensorGraphs.Object.unit_identity _, fun i => nomatch i⟩
  · intro h
    let U : (Spec (CommRingCat.of ℤ)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    have e := (h.1 U).1 () (1 : Γ(Spec (CommRingCat.of ℤ), U.1))
    change (1 : Γ(Spec (CommRingCat.of ℤ), U.1)) = 0 at e
    have a := congrArg (fun x => (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom x) e
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa only [map_one, map_zero] using a)

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains.Example
