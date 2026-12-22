import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleExamples
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainExamples
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainSpecified
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainEquationChange

/-! # Separating the three coefficient hypotheses on an integer tensor model

## Implementation notes

Use the unit tensor as the input of a relation and a partial operation
in Theorem 22.2a(1). Its scalar coordinate can be restricted to the even
integers and sent to half its value. This makes failure visible after
reduction modulo two. Varying the relation and domain separately tests
the distinction between recording a relation by its image and keeping
every original inclusion injective. A model with no partial symbols
would leave the admissibility test vacuous.
-/

noncomputable section

namespace SHIGURE.Reconstruction.TensorDomains.IntegerTests

open CategoryTheory TensorRealization Extension DomainExamples SemanticChanges.TensorTheory
open scoped TensorProduct

/-- Input coordinates identifying the empty tensor product with the integers. -/
def coordinate : ℤ ⊗[ℤ] ℤ ≃ₗ[ℤ] Input :=
  scalarUnit.trans (inputTensorUnit ℤ ordinary.assemble.carrier).symm

/-- The output module of the original primitive table in integer coordinates. -/
def outputCoordinate : ℤ ⊗[ℤ] ℤ ≃ₗ[ℤ] Output :=
  scalarUnit.trans (eqToIso (ModuleGraphs.Data.assemble_read (ModuleCat.of ℤ ℤ)).symm).toLinearEquiv

/-- Reexpress the genuine halving graph at the partial declaration. -/
def halfTable : Object ℤ signature :=
  ⟨ordinary, fun _ => DomainTables.read ⊤,
    fun _ => halves.change ℤ coordinate outputCoordinate halves.domain.admits_unit⟩

/-- All even integer points, with their original values, occur in the typed graph. -/
theorem halfTable_point (x : ℤ) :
    (halfTable.op ()).graph.value
      ((DomainTables.unit coordinate).symm (2 * x), (DomainTables.unit outputCoordinate).symm x) := by
  apply (halves.unit_graph coordinate outputCoordinate _ _).mpr
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact halves_test x

/-- After reduction modulo two the inclusion in the typed input is no longer injective. -/
theorem half_loss : ¬ (halfTable.op ()).domain.Admits (ZMod 2) :=
  fun h => lost ((doubles.change_admits_iff (T := ZMod 2) coordinate doubles.admits_unit).mp h)

/-- Reduction modulo two is genuinely outside the flat mode. -/
theorem nonflat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro h
  exact half_loss ((flat (ZMod 2) halfTable.assemble).2 ())

/-- Halving is an isomorphism from its specified domain to the output
module. Tensoring the value map therefore keeps distinct tensor inputs. -/
private theorem half_value_injective :
    Function.Injective ((halfTable.op ()).value.baseChange (ZMod 2)) := by
  let e := halves.domain.domainEquiv ℤ coordinate halves.domain.admits_unit
  let v := (doubleEquiv.symm.baseChange ℤ ℤ _ _).trans outputCoordinate
  have q : (halfTable.op ()).value = (e.symm.trans v).toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := e.surjective x
    change (halfTable.op ()).value (e z) = v (e.symm (e z))
    rw [LinearEquiv.symm_apply_apply]
    have a := halves.value_change ℤ coordinate outputCoordinate halves.domain.admits_unit z
    have b : halves.value = doubleEquiv.symm.toLinearMap := PartialTables.value_read _ _
    change _ = outputCoordinate (halves.value.baseChange ℤ z) at a
    rw [b] at a
    exact a
  rw [q]
  exact ((e.symm.trans v).baseChange ℤ (ZMod 2) _ _).injective

/-- On this very input tensor there is no output on the reduced image
compatible with the original graph. Equal images would force equal tensors
despite the loss of injectivity. -/
theorem no_half_on_image :
    let i := (halfTable.op ()).domain.native.subtype.baseChange (ZMod 2)
    ¬ ∃ v : LinearMap.range i →ₗ[ZMod 2] ZMod 2 ⊗[ℤ] Output,
      ∀ z, v ⟨i z, ⟨z, rfl⟩⟩ = (halfTable.op ()).value.baseChange (ZMod 2) z := by
  intro i
  rintro ⟨v, hv⟩
  apply half_loss
  intro x y h
  apply half_value_injective
  exact (hv x).symm.trans ((congrArg v (Subtype.ext h)).trans (hv y))

/-- A split inclusion on the whole input, with an explicit witness used only in the proof. -/
theorem top_split : (DomainTables.read (⊤ : Submodule ℤ Input)).Split := by
  refine ⟨(LinearMap.id : Input →ₗ[ℤ] Input).codRestrict ⊤ (fun _ => Submodule.mem_top), ?_⟩
  exact LinearMap.ext fun _ => Subtype.ext rfl

/-- Independent membership and graph tests distinguish the positive and negative
split cases without a chosen splitting in the diagram. -/
theorem split_tests :
    Split (table ⊤ ⊤).assemble ∧ ¬ Split halfTable.assemble ∧
      localSplit ℤ signature (table ⊤ ⊤) ∧ ¬ localSplit ℤ signature halfTable := by
  have p : Split (table ⊤ ⊤).assemble := ⟨fun _ => top_split, fun _ => top_split⟩
  have n : ¬ Split halfTable.assemble := fun h => half_loss ((h.keeps (ZMod 2)).2 ())
  exact ⟨p, n, (localSplit_iff _).mpr p, fun h => n ((localSplit_iff _).mp h)⟩

/-- Any flat coefficient map preserves the nonsplit example. The split model
works at every coefficient map, even the one that loses the even inclusion. -/
theorem arbitrary_tests (S : Type) [CommRing S] [Algebra ℤ S] :
    letI : Module ℤ S := Algebra.toModule
    Keeps S (table ⊤ ⊤).assemble ∧ (Module.Flat ℤ S → Keeps S halfTable.assemble) := by
  letI : Module ℤ S := Algebra.toModule
  exact ⟨split_tests.1.keeps S, fun h => @flat ℤ _ signature S _ _ h halfTable.assemble⟩

/-- Each of the two single-map tests has an actual positive and negative instance. -/
theorem coefficient_tests :
    Allows ℤ halfTable.assemble ∧ Keeps ℤ halfTable.assemble ∧
      ¬ Allows (ZMod 2) halfTable.assemble ∧ ¬ Keeps (ZMod 2) halfTable.assemble :=
  ⟨(keeps_unit _).2, keeps_unit _, fun h => half_loss (h ()), fun h => half_loss (h.2 ())⟩

/-- Only the relation uses the even inclusion. The partial map remains total. -/
def relationOnly : Object ℤ signature := table (halfTable.op ()).domain.native ⊤

/-- The specified-domain mode still extends this partial operation, but
preserving the relation inclusion would exclude that change. -/
theorem relation_test :
    relationOnly.assemble.AdmitsBaseChange ∧ Allows (ZMod 2) relationOnly.assemble ∧
      ¬ Keeps (ZMod 2) relationOnly.assemble :=
  ⟨fun _ S _ _ => top_split.admits S, fun _ => top_split.admits _, fun h => half_loss (h.1 ())⟩

/-- One written theory with exactly these two extra declarations. -/
def theory : Specified.Presentation ℤ where
  totalTheory := {
    signature := { signature with
      Rel := Empty
      Partial := Empty
      relInputs := Empty.elim
      partialArity := Empty.elim }
    fullDomain := ⟨inferInstance, inferInstance⟩
    LawName := Empty
    law := Empty.elim }
  Rel := Unit
  Partial := Unit
  relInputs _ := []
  partialArity _ := ⟨[], ()⟩

/-- The actual Part 3 condition can separate these models even in the absence
of a written Law, solely by testing the partial inclusion. -/
theorem specified_tests :
    SpecifiedTables.conditions theory (CommAlgCat.of ℤ ℤ) relationOnly ∧
      ¬ SpecifiedTables.conditions theory (CommAlgCat.of ℤ ℤ) halfTable :=
  ⟨⟨fun p S _ _ => relation_test.1 p S, fun l => nomatch l⟩,
    fun h => half_loss (h.1 () (ZMod 2))⟩

/-- Keeping all declarations fixed, satisfaction still depends on the written
equation. The unit identity holds and the identity-equals-zero equation fails. -/
theorem equation_tests :
    Equations.conditions (k := ℤ) (σ := signature)
      (fun _ : PUnit => ⟨.unit, .unit, .id _, .id _⟩) ℤ halfTable ∧
    ¬ Equations.conditions (k := ℤ) (σ := signature)
      (fun _ : PUnit => ⟨.unit, .unit, .id _, .zero _ _⟩) ℤ halfTable :=
  Equations.condition_tests ℤ halfTable

end SHIGURE.Reconstruction.TensorDomains.IntegerTests
