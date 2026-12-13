import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # Replace the value witness by its affine scheme point, retaining the original record

## Implementation notes

Construction 8.8 evaluates a category of fixed original records. The allowed
value admits an affine chart with unique unit-inverse coordinates. Factoring
out that chart leaves the full original record category and every comparison
as the first leg of the pullback. A combined chart for records and values
would need a separate presentation of that whole record category and its
comparisons.
-/

universe u v w

noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

section ValueWitness

variable {C E W : Type*} [Groupoid C] (evaluation : C ⥤ Discrete E) (V : Set E) (coordinates : W ≃ V)

/-- Forget membership after decoding the chosen coordinates of an allowed value to form the discrete
leg of Equation (8.1). -/
private abbrev evaluatedWitnessLeg : Discrete W ⥤ Discrete E :=
  Discrete.functor fun w => Discrete.mk (coordinates w).val

/-- Use the coordinate bijection with the allowed subset to replace the value witness in Equation
(8.1) while retaining all records. -/
private def presentedValueWitnessEquivalence :
    CategoricalPullback evaluation (evaluatedWitnessLeg V coordinates) ≌ EvaluatedFiber evaluation V where
  functor := pullbackMap (𝟭 _) (𝟭 _) (Discrete.equivalence coordinates).functor
    (Functor.leftUnitor evaluation ≪≫ (Functor.rightUnitor evaluation).symm)
    (Discrete.natIso fun _ => Iso.refl _)
  inverse := pullbackMap (𝟭 _) (𝟭 _) (Discrete.equivalence coordinates).inverse
    (Functor.leftUnitor evaluation ≪≫ (Functor.rightUnitor evaluation).symm)
    (NatIso.ofComponents
      (fun v => eqToIso (congrArg (fun t : V => Discrete.mk t.val) (coordinates.apply_symm_apply v.as)))
      (fun _ => Subsingleton.elim _ _))
  unitIso := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (Iso.refl _) ((Discrete.equivalence coordinates).unitIso.app x.snd)
      (Subsingleton.elim _ _))
    (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · change f.fst ≫ 𝟙 _ = 𝟙 _ ≫ f.fst
        simp only [Category.id_comp, Category.comp_id]
      · apply Subsingleton.elim)
  counitIso := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (Iso.refl _) ((Discrete.equivalence coordinates).counitIso.app x.snd)
      (Subsingleton.elim _ _))
    (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · change f.fst ≫ 𝟙 _ = 𝟙 _ ≫ f.fst
        simp only [Category.id_comp, Category.comp_id]
      · apply Subsingleton.elim)
  functor_unitIso_comp := by
    intro x
    apply CategoricalPullback.hom_ext
    · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      exact Category.id_comp _
    · apply Subsingleton.elim

end ValueWitness

open PolynomialEvaluationChart

variable {k : Type u} [CommRing k] {q r s : ℕ}
  (equations : Fin r → MvPolynomial (Fin q) k) (units : Fin s → MvPolynomial (Fin q) k)

/-- The affine scheme of written equations and unit conditions on the value
tuple, with unit inverses adjoined by the original chart construction. -/
def polynomialValueWitnessChart : PolynomialEvaluationChart k where
  coordinateCount := q
  equationCount := r
  unitCount := s
  equation := equations
  unitValue := units

variable {C : Type v} [Groupoid.{w} C] (T : Over (Scheme.Spec.obj (Opposite.op (CommRingCat.of k))))
  (evaluation : C ⥤ Discrete (Fin q → (Γ(T.left, ⊤) : Type u)))

/-- Replacing each allowed value by its unique affine scheme test point
leaves the original solution and all its comparison data in the first leg.
The inverse recovers the unit-inverse coordinates through `schemePointEquiv`. -/
noncomputable def schemeValueConditionalEquivalence :
    letI := SHIGURE.globalSectionsAlgebra T
    let chart := polynomialValueWitnessChart equations units
    CategoricalPullback evaluation
      (Discrete.functor (fun x : T ⟶ SHIGURE.specOver chart.CoordinateRing =>
        Discrete.mk (chart.schemePointEquiv T x).val)) ≌
      EvaluatedFiber evaluation (valueLocus equations units Γ(T.left, ⊤)) := by
  letI := SHIGURE.globalSectionsAlgebra T
  exact presentedValueWitnessEquivalence evaluation (valueLocus equations units Γ(T.left, ⊤))
    ((polynomialValueWitnessChart equations units).schemePointEquiv T)

/-- Simplify the first projection of the transported object to its original record. -/
@[simp] theorem schemeValueConditionalEquivalence_functor_obj_fst
    (x : letI := SHIGURE.globalSectionsAlgebra T
      let chart := polynomialValueWitnessChart equations units
      CategoricalPullback evaluation
        (Discrete.functor (fun point : T ⟶ SHIGURE.specOver chart.CoordinateRing =>
          Discrete.mk (chart.schemePointEquiv T point).val))) :
    ((schemeValueConditionalEquivalence equations units T evaluation).functor.obj x).fst = x.fst := rfl

/-- Simplify the first projection of the transported comparison to its original record map. -/
@[simp] theorem schemeValueConditionalEquivalence_functor_map_fst
    {x y : letI := SHIGURE.globalSectionsAlgebra T
      let chart := polynomialValueWitnessChart equations units
      CategoricalPullback evaluation
        (Discrete.functor (fun point : T ⟶ SHIGURE.specOver chart.CoordinateRing =>
          Discrete.mk (chart.schemePointEquiv T point).val))} (f : x ⟶ y) :
    ((schemeValueConditionalEquivalence equations units T evaluation).functor.map f).fst = f.fst := rfl

/-- Simplify the first projection of the transported object to its original record. -/
@[simp] theorem schemeValueConditionalEquivalence_inverse_obj_fst
    (x : letI := SHIGURE.globalSectionsAlgebra T
      EvaluatedFiber evaluation (valueLocus equations units Γ(T.left, ⊤))) :
    ((schemeValueConditionalEquivalence equations units T evaluation).inverse.obj x).fst = x.fst := rfl

/-- Simplify the first projection of the transported comparison to its original record map. -/
@[simp] theorem schemeValueConditionalEquivalence_inverse_map_fst
    {x y : letI := SHIGURE.globalSectionsAlgebra T
      EvaluatedFiber evaluation (valueLocus equations units Γ(T.left, ⊤))} (f : x ⟶ y) :
    ((schemeValueConditionalEquivalence equations units T evaluation).inverse.map f).fst = f.fst := rfl

end SHIGURE.ConstrainedChanges
