import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Rules

/-! # Identification with the conditional changes of Chapter 8

## Implementation notes

The fibers of the pseudofunctorial construction are definitionally Chapter 8's
two successive pullbacks. The comparison with the strict fiber of the projection
inserts just the unit on each record arrow. In particular it is bijective on
objects. We also compare the transport with the separate conditional-fiber map
of Construction 8.8, so identifications and comparison arrows survive changes
of coefficients. The final specialization reads the source or target from the
actual changes, keeping the diagram on the fixed declarations.
-/

universe b h v u w m k r s t

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges

variable {U : Type b} [Category.{h} U]

namespace Evaluation

variable {R : Records.{b,h,v,u,w,m} U} (A : Evaluation.{b,h,v,u,w,m,k} R)

/-- Construction 8.8 takes groupoid structures. Here the inverse on records
is the one supplied by invertibility in each admissible record category. -/
local instance recordGroupoid (a : U) : Groupoid (R.changes.obj ⟨a⟩) :=
  @Groupoid.ofIsGroupoid _ _ (R.groupoid a)

/-- Construction 20.5, the original category assigned to an input is literally
the two successive pullbacks of Construction 8.8. -/
theorem family_obj_eq_conditionalFiber (a : U) :
    A.family.obj ⟨a⟩ =
      Cat.of (ConditionalFiber (R.endpoint.app a) (R.input a) (A.atPoint a) (A.allowed.obj a)) :=
  rfl

/-- Construction 20.5, the strict fiber of the projection is the conditional
fiber of Construction 8.8 with its endpoint-dependent evaluation. This applies
to fixed and moving rules, including changes of coefficient. -/
def conditionalStrict (a : U) :
    ConditionalFiber (R.endpoint.app a) (R.input a) (A.atPoint a) (A.allowed.obj a) ≌
      A.projection.Fiber a :=
  A.strictEquivalence a

/-- The comparison with Chapter 8 is an identification on objects, beyond
essential surjectivity. It preserves all witnesses of the admissible rule. -/
theorem conditionalStrict_bijective (a : U) :
    Function.Bijective (A.conditionalStrict a).functor.obj :=
  (verticalObjects A.family a).bijective

/-- In the strict fiber the original record comparison is recovered by
removing the specified comparison for identity transport. -/
theorem conditionalStrict_map {a : U}
    {x y : ConditionalFiber (R.endpoint.app a) (R.input a) (A.atPoint a) (A.allowed.obj a)}
    (f : x ⟶ y) :
    ((A.conditionalStrict a).functor.map f).val.fiber.fst.fst =
      (R.changes.mapId ⟨a⟩).hom.toNatTrans.app x.fst.fst ≫ f.fst.fst := rfl

/-- Construction 20.5, the full marked two-fiber compared directly to
Chapter 8. The inverse uses the identity mark at the selected input. -/
def conditionalTwo (a : U) :
    EndpointFiber A.projection a ≌
      ConditionalFiber (R.endpoint.app a) (R.input a) (A.atPoint a) (A.allowed.obj a) :=
  originalFiberEquivalence A.family a

/-- Equation (20.2a) gives the evaluation square required by the individual
coefficient map in Construction 8.8. -/
def endpointSquare {a b : U} (τ : a ⟶ b) :
    endpointFiberMap (R.changes.map τ.toLoc).toFunctor (R.models.map τ.toLoc).toFunctor
        (R.endpoint.naturality τ) (R.input a) (R.input b) (R.mark τ).symm ⋙ A.atPoint b ≅
      A.atPoint a ⋙ Discrete.functor (fun x => Discrete.mk (A.values.map τ x)) :=
  NatIso.ofComponents (fun x => Discrete.eqToIso (A.natural τ x.fst x.iso))
    (by intros; apply Subsingleton.elim)

/-- The individual change-of-coefficient map of Chapter 8 specialized to
the moving endpoint of (20.2). Its naturality follows from the primitive evaluation. -/
def chapterEightMap {a b : U} (τ : a ⟶ b) :
    ConditionalFiber (R.endpoint.app a) (R.input a) (A.atPoint a) (A.allowed.obj a) ⥤
      ConditionalFiber (R.endpoint.app b) (R.input b) (A.atPoint b) (A.allowed.obj b) :=
  conditionalFiberMap (R.changes.map τ.toLoc).toFunctor (R.models.map τ.toLoc).toFunctor
    (R.endpoint.naturality τ) (R.input a) (R.input b) (R.mark τ).symm
    (A.values.map τ) (A.allowed.obj a) (A.allowed.obj b) (fun _ h => A.allowed.map τ h)
    (A.atPoint a) (A.atPoint b) (A.endpointSquare τ)

/-- Construction 20.5 transports records, marks and values as the original
conditional-fiber map of Chapter 8, naturally in *every* comparison arrow. -/
def chapterEightTransport {a b : U} (τ : a ⟶ b) :
    (A.family.map τ.toLoc).toFunctor ≅ A.chapterEightMap τ :=
  NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso
      (CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by simp; rfl))
      (Iso.refl _) (by apply Discrete.instSubsingletonDiscreteHom _ _ |>.elim))
    (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · apply CategoricalPullback.hom_ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · apply Discrete.instSubsingletonDiscreteHom _ _ |>.elim
      · apply Discrete.instSubsingletonDiscreteHom _ _ |>.elim)

end Evaluation

section ActualChanges

variable {S : RuleShape.{r}} {H : RuleData.{r,u} S}
  [Groupoid.{v} (H.Data S.outputType)] {Q : AdmissibleData H} [IsGroupoid U]
  {K : Type s} [Category.{t} K] {D : Type*} [Category D] {M : Type m} [Category.{w} M]
  (restriction : AdmissibleGroupoid H Q ⥤ K ⥤ D) (diagram : K ⥤ D)
  (Φ : AdmissibleGroupoid H Q ⥤ ChangeGroupoid M) (p : EndpointChoice)
  (a : U ⥤ ModelGroupoid M)

/-- Construction 20.5 for a specified rule and fixed diagram, with either
endpoint of the underlying change selected by Chapter 8's `EndpointChoice`. -/
def actualStrict
    (A : Evaluation (fixedRule restriction diagram (Φ ⋙ p.functor M) a)) (i : U) :
    ConditionalFiber
      (CategoricalPullback.π₁ restriction ((Functor.const (Discrete PUnit.{1})).obj diagram) ⋙
        Φ ⋙ p.functor M)
      (a.obj i) (A.atPoint i) (A.allowed.obj i) ≌ A.projection.Fiber i :=
  A.conditionalStrict i

end ActualChanges

section ActualMoving

variable {S : RuleShape.{r}} {H : U → RuleData.{r,u} S}
  [∀ i : U, Groupoid.{v} ((H i).Data S.outputType)]
  {Q : ∀ i, AdmissibleData (H i)} (T : RuleRecordTransport Q)
  {M : Type m} [Category.{w} M]
  (Φ : ∀ i, AdmissibleGroupoid (H i) (Q i) ⥤ ChangeGroupoid M)
  (p : EndpointChoice)
  (β : ∀ {i j : U} (τ : i ⟶ j),
    ((semanticRuleFamily T).map τ.toLoc).toFunctor ⋙ Φ j ⋙ p.functor M ≅ Φ i ⋙ p.functor M)
  (unitLaw : ∀ (i : U) (c : AdmissibleGroupoid (H i) (Q i)), (β (𝟙 i)).hom.app c =
    (Φ i ⋙ p.functor M).map (((semanticRuleFamily T).mapId ⟨i⟩).hom.toNatTrans.app c))
  (compLaw : ∀ {i j k : U} (τ : i ⟶ j) (σ : j ⟶ k)
    (c : AdmissibleGroupoid (H i) (Q i)), (β (τ ≫ σ)).hom.app c =
    (Φ k ⋙ p.functor M).map
        (((semanticRuleFamily T).mapComp τ.toLoc σ.toLoc).hom.toNatTrans.app c) ≫
      (β σ).hom.app (((semanticRuleFamily T).map τ.toLoc).toFunctor.obj c) ≫ (β τ).hom.app c)

/-- The moving-rule endpoint of Construction 20.5 from the actual changes of
Chapter 8. Only the chosen endpoint needs a natural comparison β. Its unit and
compositor are the ones induced by the primitive record transport T. -/
def actualEndpoint : FamilyComparison (semanticRuleFamily T) (constant U (ModelGroupoid M)) where
  app i := Φ i ⋙ p.functor M
  naturality τ := β τ
  unit i c := (Category.comp_id _).trans (unitLaw i c)
  composition τ σ c := (Category.comp_id _).trans (compLaw τ σ c)

variable [IsGroupoid U] (a : U ⥤ ModelGroupoid M)
  (A : Evaluation (fromRule T (actualEndpoint T Φ p β unitLaw compLaw) a))

/-- The literal two equations for moving-rule comparisons in Construction
20.5 with source or target selected independently of the evaluation. -/
theorem actualMoving_square {x y : A.Total} (f : x ⟶ y) :
    (p.functor M).map ((Φ y.base).map f.fiber.fst.fst) ≫ y.fiber.fst.iso.hom =
      (β f.base).hom.app x.fiber.fst.fst ≫ x.fiber.fst.iso.hom ≫ a.map f.base ∧
    y.fiber.snd.as.val = A.values.map f.base x.fiber.snd.as.val :=
  ((A.comparisons x y) f).2.property

/-- For the actual moving admissible rule the full two-fiber over an input
recovers the original conditional changes there. -/
def actualMovingTwo (i : U) :
    EndpointFiber A.projection i ≌
      ConditionalFiber (Φ i ⋙ p.functor M) (a.obj i) (A.atPoint i) (A.allowed.obj i) :=
  A.conditionalTwo i

end ActualMoving

end SHIGURE.SolutionFamily
