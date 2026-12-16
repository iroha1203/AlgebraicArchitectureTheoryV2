import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftCriterion
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineExamples

/-!
# A prescribed endpoint over the two residue rings (Corollary 8.9)

Use the marked target of the quadratic family. Keep the entire candidate
and identification in the reduction, and vary only the constant equation
on a common unit locus.
-/

noncomputable section
namespace SHIGURE.ConditionalLift.MarkedTest
open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates ConstrainedChanges PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialDiagramComparisonExamples
  GeneralQuadraticExamples FinitePolynomialConditionalAffine FullOriginalExamples SquareZero

/-- The single translation label of the marked sign example. -/
private abbrev family := fun _ : Discrete PUnit.{1} => quadraticSpec

/-- The actual finite shape with forward and inverse arrows. -/
private abbrev shape := quadraticSpec.shape

/-- The family has the indicated shape on its single component. -/
private abbrev same := fun _ : Discrete PUnit.{1} => (rfl : quadraticSpec.shape = shape)

/-- The original diagram and all its comparisons. -/
private abbrev idx := constantOriginalDiagramIndex quadraticSpec (Discrete PUnit.{1})

/-- Polynomial evaluation at the constant unit in every theory component. -/
private def ev (i : Discrete PUnit.{1}) (τ : diagramPolynomialTheory (family i)
    (originalVertexFromShape family shape same i (selectedVertex shape homEdge .source)) ≅
      fixed.of.base) : Fin 1 → ComponentPolynomial family shape same homEdge .source fixed i τ :=
  fun _ => 1

/-- The test changes only the value required to vanish. -/
private def eqn (c : ℤ) : Fin 1 → MvPolynomial (Fin 1) ℤ := fun _ => MvPolynomial.C c

/-- The common unit condition. -/
private def unitTest : Fin 1 → MvPolynomial (Fin 1) ℤ := fun _ => 1

/-- The chart coordinates of the original target with its identity comparison. -/
private def integral : ChartPoint (S := ℤ) family shape same homEdge .source fixed := by
  letI := indexedSemanticGroupoid (R := ℤ) family shape same idx
  let F := FinitePolynomialConditional.endpoint (R := ℤ) family shape same idx homEdge .source
  exact (chartEndpointObjectEquiv (S := ℤ) family shape same idx homEdge .source fixed).symm
    (endpointFiberObj F (fixedAtTest (S := ℤ) fixed) targetDiagram (Iso.refl _))

/-- The chart coefficients of the lifted target. -/
private def upper := chartCoefficientPoint family shape same homEdge .source fixed
  (Algebra.ofId ℤ (ZMod 4)) integral

/-- The reduction retains the candidate and both matrices. -/
private def lower := chartCoefficientPoint family shape same homEdge .source fixed modTwo upper

/-- The original object of the conditional fiber at the given coefficient point. -/
private def objectAt {S : Type} [CommRing S] (c : ℤ) (hc : algebraMap ℤ S c = 0)
    (x : ChartPoint (S := S) family shape same homEdge .source fixed) :
    Admissible family shape same idx homEdge .source fixed ev (eqn c) unitTest S := by
  letI := indexedSemanticGroupoid (R := S) family shape same idx
  refine ⟨chartEndpointObjectEquiv family shape same idx homEdge .source fixed x, ?_⟩
  constructor
  · intro j
    unfold eqn
    rw [MvPolynomial.aeval_C]
    exact hc
  · intro j
    unfold unitTest
    rw [map_one]
    exact isUnit_one

/-- The given reduction, with the indicated scalar equation. -/
private def reduced (c : ℤ) (hc : algebraMap ℤ (ZMod 2) c = 0) :=
  objectAt c hc lower

/-- The actual marked lifting problem of Theorem 12.2. -/
private abbrev Fiber (c : ℤ) (hc : algebraMap ℤ (ZMod 2) c = 0) :=
  Strict family shape same idx homEdge .source fixed ev (eqn c) unitTest modTwo (reduced c hc)

/-- The inverse object comparison recovers the original coordinates. -/
private theorem read_object {S : Type} [CommRing S] (c : ℤ) (hc : algebraMap ℤ S c = 0)
    (x : ChartPoint (S := S) family shape same homEdge .source fixed) :
    coordinates family shape same idx homEdge .source fixed ev (eqn c) unitTest (objectAt c hc x) =
      x := by
  letI := indexedSemanticGroupoid (R := S) family shape same idx
  exact (chartEndpointObjectEquiv (S := S) family shape same idx homEdge .source fixed).symm_apply_apply x

/-- The member in the larger ring recovers exactly the original marked coordinates. -/
private theorem positive : Nonempty (Fiber 0 (map_zero _)) := by
  refine ⟨⟨objectAt 0 (map_zero _) upper, ?_⟩⟩
  unfold reduced
  rw [read_object, read_object]
  rfl

/-- The scalar two is zero in the residue field. -/
private theorem two : algebraMap ℤ (ZMod 2) 2 = 0 := by rw [map_ofNat]; decide

/-- No candidate or change of identification over the larger ring can satisfy the test. -/
private theorem negative : ¬ Nonempty (Fiber 2 two) := by
  rintro ⟨x⟩
  have h := x.val.property.1 0
  simp only [eqn, map_ofNat] at h
  exact (by decide : (2 : ZMod 4) ≠ 0) h

section
variable {k R S U : Type} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  [Algebra R U] [Algebra k U] [IsScalarTower k R U]
  {I : Type} [Groupoid.{0} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{0}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
  {q s t : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) P Q same edge side a i τ)
  (equations : Fin s → MvPolynomial (Fin q) R)
  (units : Fin t → MvPolynomial (Fin q) R)
  (π : S →ₐ[R] U) (hp : Function.Surjective π)
  (y : Admissible P Q same T edge side a polynomials equations units U)

/-- Read the specified class before expanding the particular quadratic chart. -/
private def classAt :=
  let f := (represented P Q same T edge side a polynomials equations units).symm y
  Cotangent.specifiedExt (CommAlgCat.of R
    (componentConditionalChart P Q same edge side a polynomials equations units
      f.1 f.2.1).CoordinateRing) f.2.2 π hp

/-- Use the component of the given object to avoid expanding the large
quadratic model in the proof of the round trip. -/
private theorem classAt_zero (h : RingHom.ker π ^ 2 = ⊥) :
    classAt P Q same T edge side a polynomials equations units π hp y = 0 ↔
    Nonempty (Strict P Q same T edge side a polynomials equations units π y) := by
  let e := represented (S := U) P Q same T edge side a polynomials equations units
  let f := e.symm y
  have w := endpointZero P Q same T edge side a polynomials equations units π
    f.1 f.2.1 f.2.2 hp h
  exact w.trans (iff_of_eq (congrArg
    (fun z => Nonempty (Strict P Q same T edge side a polynomials equations units π z))
    (e.apply_symm_apply y)))

end

/-- The specified Ext class at the component read off from the marked object. -/
private def obstructionAt (c : ℤ) (hc : algebraMap ℤ (ZMod 2) c = 0) :=
  classAt family shape same idx homEdge .source fixed ev (eqn c) unitTest
    modTwo MarkedLift.surjective_modTwo (reduced c hc)

/-- Apply the conditional criterion at the original object, using both round trips. -/
private theorem criterion (c : ℤ) (hc : algebraMap ℤ (ZMod 2) c = 0) :
    obstructionAt c hc = 0 ↔ Nonempty (Fiber c hc) :=
  classAt_zero family shape same idx homEdge .source fixed ev (eqn c) unitTest
    modTwo MarkedLift.surjective_modTwo (reduced c hc) four_square

/-- The same fixed identification has opposite lift and obstruction tests
for the two constant equations over the same unit locus. -/
theorem marked_contrast :
    Nonempty (Fiber 0 (map_zero _)) ∧ ¬ Nonempty (Fiber 2 two) ∧
      obstructionAt 0 (map_zero _) = 0 ∧ obstructionAt 2 two ≠ 0 :=
  ⟨positive, negative, (criterion _ _).mpr positive, fun h => negative ((criterion _ _).mp h)⟩

end SHIGURE.ConditionalLift.MarkedTest
