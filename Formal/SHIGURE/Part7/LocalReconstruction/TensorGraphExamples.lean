import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphAffine

/-! # Tensor tests on one integer carrier (Theorem 22.2a)

## Implementation notes

The unit object of the tensor syntax is available even when there
are no operation names. We keep one actual sort so that its linear
comparisons and stalk ranks can also be tested on the same table.
A second signature compares two distinct nullary names. This exercises
the two primitive leaves of the tensor syntax independently.
-/

noncomputable section
namespace SHIGURE.Reconstruction.TensorGraphs.IntegerTests

open SemanticChanges.TensorTheory ModuleGraphs

/-- One sort and no primitive operation names. -/
def signature : Signature.{0} :=
  ⟨Unit, Empty, Empty, Empty, Empty, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

/-- The free integer module on one generator, represented by its three operation families. -/
def table : Object ℤ signature :=
  ⟨fun _ => Local.read (ModuleCat.of ℤ ℤ), (fun f => nomatch f), (fun q => nomatch q)⟩

/-- Compare the identity of the tensor unit with a chosen structural map. -/
def presentation (rhs : TensorExpression ℤ signature .unit .unit) : Presentation ℤ :=
  ⟨signature, ⟨show IsEmpty Empty from inferInstance, show IsEmpty Empty from inferInstance⟩,
    Unit, fun _ => ⟨.unit, .unit, .id _, rhs⟩⟩

/-- The same concrete table accepts the identity and rejects the zero map on the unit. -/
theorem unit_tests :
    conditions (presentation (.id _)) ℤ table ∧
    ¬ conditions (presentation (.zero _ _)) ℤ table :=
  ⟨fun _ => table.unit_identity, fun h => table.unit_nonzero (h ())⟩

/-- The component of the all-zero endomorphism cannot distinguish zero and one. -/
theorem zero_map :
    ∃ f : table ⟶ table, ¬ Function.Injective (FunctionGraph.value (f.onSort ()).val) := by
  let f : table ⟶ table :=
    ⟨fun s => Local.graph 0, (fun i => nomatch i), (fun j => nomatch j)⟩
  refine ⟨f, fun h => ?_⟩
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (@h (0 : ℤ) (1 : ℤ) rfl)

/-- The affine version keeps the same tensor equation and has no extra polynomial tests. -/
def affine : RealizationFamilies.AffineLawPresentation ℤ signature where
  tensorIndex := Unit
  tensorLaw _ := ⟨.unit,.unit,.id _,.id _⟩
  polynomialIndex := Empty
  inputs := Empty.elim
  output := Empty.elim
  polynomialLaw i := nomatch i

/-- Both the successful and the failed rank test are evaluated on the same affine tables. -/
theorem affine_tests :
    affineTests affine (fun _ => 1) (RingHom.id ℤ) table ∧
    ¬ affineTests affine (fun _ => 2) (RingHom.id ℤ) table :=
  ⟨⟨fun _ => Local.integer_rank.1, fun _ => table.unit_identity, fun i => nomatch i⟩,
    fun h => Local.integer_rank.2 (h.1 ())⟩

/-- Distinct names for one nullary total operation and one nullary quantity. -/
def marks : Signature.{0} :=
  ⟨Unit, Unit, Empty, Empty, Unit, fun _ => ⟨[], ()⟩, Empty.elim, Empty.elim,
    fun _ => ⟨[], ()⟩⟩

/-- A constant is a multilinear table in the empty family of arguments. -/
def mark (z : ℤ) :
    Operation (fun _ : Unit => Local.read (ModuleCat.of ℤ ℤ)) ⟨[], ()⟩ :=
  ⟨FunctionGraph.ofFun fun _ => z, by
    constructor
    · intro _ _ i
      nomatch i.2
    · intro _ _ i
      nomatch i.2⟩

/-- The two constant entries are chosen independently on a fixed module. -/
def marked (a b : ℤ) : Object ℤ marks :=
  ⟨fun _ => Local.read (ModuleCat.of ℤ ℤ), fun _ => mark a, fun _ => mark b⟩

/-- Testing the written equation of the two leaves recovers precisely equality
of the original integers, even when the operations have no inputs. -/
theorem marked_iff (a b : ℤ) :
    (marked a b).Satisfies ⟨.arguments [], .sort (), .total (), .quantity ()⟩ ↔ a = b := by
  constructor
  · intro h
    let A := marked a b
    let x : ∀ i : TensorPosition ([] : List Unit), (A.carrier i.1).carrier :=
      fun i => nomatch i.2
    have he : A.evaluate (.total ()) (PiTensorProduct.tprod ℤ x) =
        A.evaluate (.quantity ()) (PiTensorProduct.tprod ℤ x) :=
      h (PiTensorProduct.tprod ℤ x)
    rw [Object.evaluate_total, Object.evaluate_quantity] at he
    change FunctionGraph.value (mark a).val x = FunctionGraph.value (mark b).val x at he
    simpa only [mark, FunctionGraph.value_ofFun] using he
  · rintro rfl
    intro x
    rfl

/-- The same named comparison is true for the equal entries and false when
the sole quantity is changed. -/
theorem marked_tests :
    (marked 1 1).Satisfies ⟨.arguments [], .sort (), .total (), .quantity ()⟩ ∧
      ¬ (marked 1 0).Satisfies ⟨.arguments [], .sort (), .total (), .quantity ()⟩ :=
  ⟨(marked_iff 1 1).mpr rfl, fun h => one_ne_zero ((marked_iff 1 0).mp h)⟩

end SHIGURE.Reconstruction.TensorGraphs.IntegerTests
