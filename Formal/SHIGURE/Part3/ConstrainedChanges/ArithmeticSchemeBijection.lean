import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSolutionObjectEquiv

/-! # The actual solution objects before forgetting bases

## Implementation notes

Transport the discrete condition through the unit while keeping the
object function of the equivalence on the nose.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory CategoryTheory.Limits

open FinitePolynomialConditionalAffine

variable {X Y Z : Type*} [Groupoid X] [Groupoid Y] (e : X ≌ Y)
  (bij : Function.Bijective e.functor.obj) (ev : X ⥤ Discrete Z) (V : Set Z)

/-- The underlying object comparison of Corollary 8.9 transports
membership by invariance under the unit isomorphism. -/
def evaluatedBijection :
    EvaluatedFiber ev V ≃ EvaluatedFiber (e.inverse ⋙ ev) V :=
  (solutionObjectEquiv ev V).symm.trans
    (((Equiv.ofBijective _ bij).subtypeEquiv (p := fun x => (ev.obj x).as ∈ V)
      (q := fun y => (ev.obj (e.inverse.obj y)).as ∈ V) (fun x => by
        exact iff_of_eq (congrArg (fun z => z ∈ V) (Discrete.eq_of_hom (ev.map (e.unitIso.hom.app x)))))).trans
      (solutionObjectEquiv (e.inverse ⋙ ev) V))

/-- Taking the inverse presentation on the evaluated fibers yields
precisely the same object map as the basis-preserving readout. -/
theorem evaluatedBijection_obj (x : EvaluatedFiber ev V) :
    (evaluatedPresentation e.symm ev V).inverse.obj x = evaluatedBijection e bij ev V x := by
  apply (solutionObjectEquiv (e.inverse ⋙ ev) V).symm.injective
  exact Subtype.ext rfl


/-- The comparison of solution objects lies over the original record. -/
theorem evaluatedPoint_record {A : Type*} (i : A ≃ EvaluatedFiber ev V) (p : A)
    (x : X) (h : (i p).fst = x) :
    (i.trans (evaluatedBijection e bij ev V) p).fst = e.functor.obj x := by
  subst x
  rfl

/-- Compatibility of the point and groupoid comparisons under composition. -/
theorem evaluatedGroupoid_point {A : Type*} [Groupoid A]
    (g : A ≌ EvaluatedFiber ev V) (i : A ≃ EvaluatedFiber ev V) (p : A)
    (h : g.functor.obj p = i p) :
    (g.trans (evaluatedPresentation e.symm ev V).symm).functor.obj p =
      i.trans (evaluatedBijection e bij ev V) p := by
  change (evaluatedPresentation e.symm ev V).inverse.obj (g.functor.obj p) =
    evaluatedBijection e bij ev V (i p)
  rw [h]
  exact evaluatedBijection_obj e bij ev V _


/-- Point comparison for Corollary 8.9. A bijection on objects and the given record projection
identify the independent record underlying each transported solution. -/
def pointsOverRecords {A : Type*} (i : A ≃ EvaluatedFiber ev V)
    (record : A → X) (h : ∀ p, (i p).fst = record p) :
    {j : A ≃ EvaluatedFiber (e.inverse ⋙ ev) V //
      ∀ p, (j p).fst = e.functor.obj (record p)} :=
  ⟨i.trans (evaluatedBijection e bij ev V),
    fun p => evaluatedPoint_record e bij ev V i p (record p) (h p)⟩

/-- Compatibility lemma for Corollary 8.9. Agreement at one input lets the groupoid equivalence and
the point bijection name the same transported solution. -/
def groupoidOverPoints {A : Type*} [Groupoid A]
    (g : A ≌ EvaluatedFiber ev V) (i : A ≃ EvaluatedFiber ev V)
    (p : A) (h : g.functor.obj p = i p) :
    {y : EvaluatedFiber (e.inverse ⋙ ev) V //
      y = (g.trans (evaluatedPresentation e.symm ev V).symm).functor.obj p ∧
      y = i.trans (evaluatedBijection e bij ev V) p} :=
  ⟨_, rfl, evaluatedGroupoid_point e bij ev V g i p h⟩

end SHIGURE.ConstrainedChanges.DiagramLaws
