import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialBounds
import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationDegreeExamples

/-! # Concrete tests of free polynomial reconstruction

## Implementation notes

The degree tests for Theorem 22.2a(3) use the Part 3 interpretation that applies the target
quantity twice. We keep that model fixed while changing the permitted
degree and the rank predicate. The many-sort example checks the Law itself
on tables and the effect of the same quantity on linear comparisons.
-/

namespace SHIGURE.Reconstruction.Polynomial.Witnesses

open CategoryTheory MvPolynomial PolynomialRealizations ConstrainedChanges.PolynomialNaturalMaps
open NaturalInterpretationDegreeExamples

noncomputable section

/-- Naturality forces the image of the zero input to agree with its
reduction. Altering only the proposed value modulo two is impossible. -/
theorem naturality_test :
    (∃ G : Graph ℤ Unit Unit, G.app ℤ 0 () = 0 ∧ G.app (ZMod 2) 0 () = 0) ∧
    ¬ ∃ G : Graph ℤ Unit Unit, G.app ℤ 0 () = 0 ∧ G.app (ZMod 2) 0 () = 1 := by
  refine ⟨⟨Graph.identity ℤ Unit, ?_, ?_⟩, ?_⟩
  · simp only [Graph.app_identity, Pi.zero_apply]
  · simp only [Graph.app_identity, Pi.zero_apply]
  rintro ⟨G, hz, ho⟩
  let f := Algebra.ofId ℤ (ZMod 2)
  have e : f (G.app ℤ 0 ()) = G.app (ZMod 2) (f ∘ (0 : Unit → ℤ)) () :=
    G.natural.naturality f 0 ()
  have h : f ∘ (0 : Unit → ℤ) = 0 := funext fun _ => map_zero f
  rw [hz, map_zero, h, ho] at e
  exact zero_ne_one e

/-- The base-ring values of the square and identity coincide in characteristic
two on the two-element field. Their generic graph observations distinguish them. -/
theorem base_points_insufficient :
    let F : Graph (ZMod 2) Unit Unit := Graph.readPolynomial (fun _ => X () ^ 2)
    let G : Graph (ZMod 2) Unit Unit := Graph.readPolynomial (fun _ => X ())
    (∀ x, F.app (ZMod 2) x = G.app (ZMod 2) x) ∧
      F.app (MvPolynomial Unit (ZMod 2)) X ≠ G.app (MvPolynomial Unit (ZMod 2)) X := by
  intro F G
  constructor
  · intro x
    funext j
    have sq : ∀ a : ZMod 2, a ^ 2 = a := by decide
    simp only [F, G, Graph.app_readPolynomial, map_pow, aeval_X, sq]
  · intro h
    have e := congrFun h ()
    simp only [F, G, Graph.app_readPolynomial, map_pow, aeval_X] at e
    have degree := congrArg totalDegree e
    rw [totalDegree_X_pow, totalDegree_X] at degree
    exact (by decide : ¬ (2 : ℕ) = 1) degree

/-- Over the base field the square and identity pass the same linearity
tests. At the free algebra multiplication by the generic scalar separates
them, so only the identity is an admissible comparison. -/
theorem linearity_requires_algebras :
    let F : Graph (ZMod 2) Unit Unit := Graph.readPolynomial (fun _ => X () ^ 2)
    let G : Graph (ZMod 2) Unit Unit := Graph.readPolynomial (fun _ => X ())
    (∀ x, F.app (ZMod 2) x = x) ∧
      (∃ d : LinearGraph (ZMod 2) Unit Unit, d.graph = G) ∧
      ¬ ∃ d : LinearGraph (ZMod 2) Unit Unit, d.graph = F := by
  intro F G
  have hid (A : CommAlgCat (ZMod 2)) (x : Unit → A) : G.app A x = x := by
    funext i
    cases i
    simp only [G, Graph.app_readPolynomial, aeval_X]
  obtain ⟨base, distinguish⟩ := base_points_insufficient
  refine ⟨fun x => (base x).trans (hid (CommAlgCat.of (ZMod 2) (ZMod 2)) x), ?_, ?_⟩
  · exact ⟨⟨G, fun A x y => by rw [hid, hid, hid], fun A a x => by rw [hid, hid]⟩, rfl⟩
  · rintro ⟨d, hd⟩
    let P := MvPolynomial Unit (ZMod 2)
    let A := CommAlgCat.of (ZMod 2) P
    have hgen : (X () : P) • (1 : Unit → P) = X := by
      funext i
      cases i
      exact mul_one _
    have h1 : F.app P 1 = 1 := by
      funext i
      simp only [F, Graph.app_readPolynomial, map_pow, aeval_X, Pi.one_apply, one_pow]
    have hl := d.smul A (X ()) 1
    rw [hd] at hl
    apply distinguish
    calc
      F.app P X = F.app P (X () • 1) := congrArg (F.app P) hgen.symm
      _ = X () • F.app P 1 := hl
      _ = X := by rw [h1, hgen]
      _ = G.app P X := (hid A X).symm

/-- The coefficient test accepts a killed coefficient and rejects an
extra target monomial, including when the source support is empty. -/
theorem coefficient_test :
    (Graph.readPolynomial (fun _ : Unit => C ((0, 1) : ℤ × ℤ) * X ())).CoefficientTests
      (Graph.readPolynomial (fun _ => 0)) (RingHom.fst ℤ ℤ) (Equiv.refl Unit) (Equiv.refl Unit) ∧
    ¬ (Graph.readPolynomial (fun _ : Unit => (0 : MvPolynomial Unit (ℤ × ℤ)))).CoefficientTests
      (Graph.readPolynomial (fun _ => X ())) (RingHom.fst ℤ ℤ) (Equiv.refl Unit) (Equiv.refl Unit) := by
  rw [← Graph.transports_iff_coefficients, ← Graph.transports_iff_coefficients]
  exact ⟨Graph.annihilated_coefficient_admitted, Graph.extra_target_monomial_rejected⟩

/-- The rank-one pullback whose primitive is the fourth power. -/
def quarticModel : NaturalModels ℤ ModelExamples.theory := ⟨_, pulledModel⟩

/-- Local observations of the independently interpreted model. -/
def quarticTable : ModelTable ℤ ModelExamples.theory := ModelTable.read quarticModel

/-- Acceptance and rejection in Part 3 when varying only the degree or only the rank. -/
theorem native_test :
    ModelTable.nativeCondition ℤ ModelExamples.theory (fun r => r () = 1)
      (degreeBounds 4) quarticModel ∧
    ¬ ModelTable.nativeCondition ℤ ModelExamples.theory (fun r => r () = 1)
      (degreeBounds 2) quarticModel ∧
    ¬ ModelTable.nativeCondition ℤ ModelExamples.theory (fun r => r () = 2)
      (degreeBounds 4) quarticModel :=
  ⟨⟨rfl, pulledModel_has_degree_four⟩, fun h => pulledModel_not_has_degree_two h.2,
    fun h => (by decide : ¬ (1 : ℕ) = 2) h.1⟩

/-- The full primitive family detects the generic degree at its unique operation. -/
theorem primitive_test :
    quarticTable.data.Bounded (degreeBounds 4) ∧
    ¬ quarticTable.data.Bounded (degreeBounds 2) := by
  exact ⟨(Primitives.bounded_read_iff pulledModel.val _).mpr pulledModel_has_degree_four,
    fun h => pulledModel_not_has_degree_two ((Primitives.bounded_read_iff pulledModel.val _).mp h)⟩

/-- The fourth-power graph alone passes at four and fails at two. -/
theorem graph_test :
    (quarticTable.data.total ()).Bounded 4 ∧ ¬ (quarticTable.data.total ()).Bounded 2 := by
  refine ⟨primitive_test.1.1 (), ?_⟩
  intro h
  apply primitive_test.2
  refine ⟨?_, fun q => isEmptyElim q⟩
  intro f
  cases f
  exact h

/-- The table test keeps both the rank condition and the degree condition. -/
theorem table_test :
    ModelTable.tableCondition ℤ ModelExamples.theory (fun r => r () = 1)
      (degreeBounds 4) quarticTable ∧
    ¬ ModelTable.tableCondition ℤ ModelExamples.theory (fun r => r () = 1)
      (degreeBounds 2) quarticTable ∧
    ¬ ModelTable.tableCondition ℤ ModelExamples.theory (fun r => r () = 2)
      (degreeBounds 4) quarticTable :=
  ⟨⟨rfl, primitive_test.1⟩, fun h => primitive_test.2 h.2,
    fun h => (by decide : ¬ (1 : ℕ) = 2) h.1⟩

open ActualModelExamples

/-- The three-sort dynamics with the quantity replaced by the zero operation. -/
def zeroQuantity : NaturalStructure ℤ signature (fun _ => 1) where
  total := natural.total
  quantity _ :=
    { app := fun _ _ _ _ _ => 0
      naturality := fun f _ _ => map_zero f }

/-- The unchanged dynamics force the quantity to take value one at the
unit state and the zero parameter. -/
theorem zeroQuantity_rejected : ¬ theory.Holds (zeroQuantity.toStructure ℤ) := by
  intro h
  have e := (Law.holds_equality_totalValue_iff quantityTerm mixAtZero _).mp (h ())
    (Assignment.cons (fun _ => (1 : ℤ)) Assignment.empty)
  have he := congrFun e 0
  change (0 : ℤ) = 1 ^ 2 + 0 at he
  exact (by decide : ¬ (0 : ℤ) = 1 ^ 2 + 0) he

/-- The original Law is enforced even if the altered quantity is itself
a perfectly natural polynomial on all coefficient algebras. -/
theorem law_test :
    (∃ W : ModelTable ℤ theory, W.data.evaluate ℤ = natural.toStructure ℤ) ∧
    ¬ ∃ W : ModelTable ℤ theory, W.data.evaluate ℤ = zeroQuantity.toStructure ℤ := by
  refine ⟨⟨ModelTable.read ⟨_, model⟩, Primitives.evaluate_read natural ℤ⟩, ?_⟩
  rintro ⟨W, h⟩
  apply zeroQuantity_rejected
  rw [← h]
  exact W.laws (CommAlgCat.of ℤ ℤ)

/-- All the tables of the three-sort model, including its quantity. -/
def dynamics : ModelTable ℤ theory := ModelTable.read ⟨_, model⟩

/-- Identity preserves every primitive. Doubling the state fails even when
the parameter and observation comparison maps may be chosen freely. -/
theorem comparison_test :
    (∃ F : ModelTable.Hom dynamics dynamics, ∀ x, F.app ℤ .state x = x) ∧
    ¬ ∃ F : ModelTable.Hom dynamics dynamics, ∀ x j, F.app ℤ .state x j = 2 * x j := by
  refine ⟨⟨ModelTable.Hom.identity dynamics, ModelTable.Hom.app_identity (X := dynamics) ℤ .state⟩, ?_⟩
  rintro ⟨F, h⟩
  let A : NaturalModels ℤ theory := ⟨_, model⟩
  let g : A ⟶ A := eqToHom (ModelTable.assemble_read A).symm ≫
    F.assemble ≫ eqToHom (ModelTable.assemble_read A)
  apply no_doubling_modelMap
  refine ⟨g.realModelHom ℤ, ?_⟩
  intro x j
  rw [NaturalLinearPrimitiveChange.realModelHom_apply]
  simp only [g, NaturalModels.comp_apply, NaturalModels.eqToHom_apply]
  exact h x j

end

end SHIGURE.Reconstruction.Polynomial.Witnesses
