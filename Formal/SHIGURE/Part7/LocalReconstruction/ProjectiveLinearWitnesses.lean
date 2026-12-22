import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelTests
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveGraphWitnesses
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationDegreeExamples

/-! # Naturality and linearity of the projective test maps

## Implementation notes

For Theorem 22.2a(3), take the actual unary signature of Part 3 and let its operation return
the input. Every constant family given by an integer module element is
then a natural family of model arrows. Evaluation at the base ring proves
that precisely the zero constant passes the independent linear tests.
The original module comes from its addition and scalar tables.
-/

namespace SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses

open CategoryTheory ConstrainedChanges.PolynomialNaturalMaps.ModelExamples
open scoped TensorProduct

noncomputable section

/-- The unary operation table reads the given input tensor. -/
def echo : Primitive (fun _ : Unit => M) [()] () where
  table := MapTable.read fun _ x => x .here
  naturality _ _ := by
    rw [MapTable.apply_read, MapTable.apply_read]
    rfl

/-- The operation is the actual projection on an arbitrary algebra. -/
theorem echo_apply (S : Type) [CommRing S] [Algebra ℤ S]
    (x : Arguments (fun _ : Unit => M) [()] S) :
    echo.app S x = x .here := by
  change echo.table.apply (CommAlgCat.of ℤ S) x = _
  simp only [echo, MapTable.apply_read]

/-- The unary primitive on the original rank-one table, with all the
original test Laws of the Part 3 unary theory. -/
def echoTable : ModelTable ℤ theory where
  data :=
    { rank := fun _ => 1
      modules := fun _ => integral
      carrierRank := fun _ => ModuleGraphs.Local.integer_rank.1
      total := fun _ => echo
      quantity := fun q => nomatch q }
  laws := fun _ l => nomatch l

/-- The rank certificate cannot be replaced by a label of two on the
unchanged table, even before imposing model Laws. -/
theorem carrier_test :
    (∃ D : Data ℤ signature, D.modules () = integral ∧ D.rank () = 1) ∧
    ¬ ∃ D : Data ℤ signature, D.modules () = integral ∧ D.rank () = 2 := by
  refine ⟨⟨echoTable.data, rfl, rfl⟩, ?_⟩
  rintro ⟨D, h, hr⟩
  have e := D.carrierRank ()
  rw [h, hr] at e
  exact ModuleGraphs.Local.integer_rank.2 e

/-- Naturality along the first projection fixes the base-ring output
of a primitive with observed zero on the product algebra. -/
theorem primitive_test :
    let z : Arguments (fun _ : Unit => M) [()] (ℤ × ℤ) := Assignment.cons 0 Assignment.empty
    let x := pushArguments (fun _ : Unit => M) [()] (AlgHom.fst ℤ ℤ ℤ) z
    (∃ P : Primitive (fun _ : Unit => M) [()] (), P.app (ℤ × ℤ) z = 0 ∧ P.app ℤ x = 0) ∧
    ¬ ∃ P : Primitive (fun _ : Unit => M) [()] (),
      P.app (ℤ × ℤ) z = 0 ∧ P.app ℤ x = (1 : ℤ) ⊗ₜ[ℤ] generator := by
  intro z x
  have transfer (P : Primitive (fun _ : Unit => M) [()] ()) (h : P.app (ℤ × ℤ) z = 0) :
      P.app ℤ x = 0 := by
    have e := P.natural (AlgHom.fst ℤ ℤ ℤ) z
    rw [h, map_zero] at e
    exact e.symm
  have h : echo.app (ℤ × ℤ) z = 0 := echo_apply _ _
  refine ⟨⟨echo, h, transfer echo h⟩, ?_⟩
  rintro ⟨P, hp, he⟩
  exact tensor_ne_zero generator generator_ne_zero (he.symm.trans (transfer P hp))

/-- Every constant is an actual morphism of the identity-operation models. -/
def constantHom (m : M) (A : CommAlgCat ℤ) : echoTable.evaluate A ⟶ echoTable.evaluate A :=
  ObjectProperty.homMk
    { onSort := fun _ _ => entry M A m
      total_comm := fun _ x => (echo_apply A
        (x.map fun _ _ => entry M A m)).symm
      quantity_comm := fun q => nomatch q
      relation_mem := fun r => nomatch r
      partial_mem := fun p => nomatch p
      partial_comm := fun p => nomatch p }

/-- These constant arrows are natural in all algebra tests. -/
def constants (m : M) : echoTable.tests ⟶ echoTable.tests where
  app := constantHom m
  naturality A B f := by
    apply Model.hom_ext
    intro s x
    change entry M B m = push M f.hom (entry M A m)
    rw [push_entry]

/-- The scalar-zero law rules out every nonzero constant comparison
on the selected algebra. -/
private theorem linear_entry_zero {R : Type} [CommRing R] (N : ModuleCat R) (S : Type)
    [CommRing S] [Algebra R S] (m : N)
    (h : IsLinearMap S (fun _ : Fiber N S => entry N S m)) : entry N S m = 0 := by
  have e := h.map_smul 0 0
  simpa only [zero_smul] using e

/-- The independent test-algebra linearity condition cuts out exactly
the zero constant among these natural model transformations. -/
theorem linear_iff (m : M) :
    (∃ η : ModelTable.LinearTests echoTable echoTable, η.val = constants m) ↔ m = 0 := by
  constructor
  · rintro ⟨⟨η, h⟩, e⟩
    change η = constants m at e
    subst η
    have he := linear_entry_zero M ℤ m (h (CommAlgCat.of ℤ ℤ) ())
    by_contra hm
    exact tensor_ne_zero m hm he
  · rintro rfl
    refine ⟨⟨constants 0, ?_⟩, rfl⟩
    intro A s
    change IsLinearMap A (fun _ : Fiber M A => entry M A 0)
    simp only [entry_zero]
    exact ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩

/-- The genuine zero transformation has a linear realization. The natural
family given by the module generator has none. -/
theorem linear_test :
    (∃ η : ModelTable.LinearTests echoTable echoTable, η.val = constants 0) ∧
    ¬ ∃ η : ModelTable.LinearTests echoTable echoTable, η.val = constants generator :=
  ⟨(linear_iff _).mpr rfl, fun h => generator_ne_zero ((linear_iff _).mp h)⟩

/-- The zero family lifts uniquely to a table comparison. The nonzero
constant family consists of genuine model arrows on every algebra and
has no lift through the functor on linear comparisons. -/
theorem constant_arrow_test :
    (∃! F : echoTable ⟶ echoTable, (ModelTable.allTests ℤ theory).map F = constants 0) ∧
    ¬ ∃ F : echoTable ⟶ echoTable, (ModelTable.allTests ℤ theory).map F = constants generator := by
  let e := ModelTable.linearTestEquiv echoTable echoTable
  obtain ⟨η, hη⟩ := linear_test.1
  refine ⟨⟨e.symm η, ?_, ?_⟩, ?_⟩
  · change (e (e.symm η)).val = constants 0
    rw [Equiv.apply_symm_apply, hη]
  · intro F h
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (h.trans hη.symm)
  · rintro ⟨F, h⟩
    exact linear_test.2 ⟨e F, h⟩

end

end SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses
