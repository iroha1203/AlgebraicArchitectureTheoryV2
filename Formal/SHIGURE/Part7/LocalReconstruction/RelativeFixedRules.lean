import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedSolutions
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRecordCoherence

/-! # Exact transport of fixed parts on typed rules (Theorem 22.5)

## Implementation notes

Use the unit supplied by the primitive labels before fixing anything.
The discrete leg on the supplementary record and the two discrete
legs for the endpoint and value then give exact transport on solutions.
-/

noncomputable section

universe b h v u w m k r z n l i j s t p q e

namespace SHIGURE.Reconstruction.Relative.RuleFamily

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily

variable {U : Type b} [Category.{h} U]
  {S : RuleShape.{r}} {H : U → RuleData.{r,u} S}
  [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]
  {Q : ∀ a, AdmissibleData (H a)} (T : RuleRecordTransport Q)
  {M : Pseudofunctor (LocallyDiscrete U) Cat.{w,m}}
  (B : FamilyComparison (semanticRuleFamily T) M)
  (point : FamilyComparison (terminalGroupoidFamily (B := U)) M)
  (d : ∀ a, RuleFields.{r,u,v,z} (H a))
  (models : ∀ a : U, Row.{m,w,n,l} (M.obj ⟨a⟩))
  {K : Pseudofunctor (LocallyDiscrete U) Cat.{s,t}}
  (restrict : FamilyComparison (semanticRuleFamily T) K)
  (diagram : FamilyComparison (terminalGroupoidFamily (B := U)) K)
  (N : ∀ a : U, Row.{t,s,p,q} (K.obj ⟨a⟩))

attribute [local instance] rawAnswers viewAnswers

local notation "P" => fromFields T B point d models
local notation "D" => Presentation.withFixed P restrict diagram N

variable (A : Evaluation.{b,h,v,max u s,w,m,k}
  ((fromCoefficientRule T B point).withFixed restrict diagram))

/-- Reading a fixed rule and transporting the resulting local solution
commutes on the entire object. This includes both chosen identifications. -/
theorem fixed_reading_push (x : A.Total) {a : U} (τ : x.base ⟶ a) :
    ((D).total A).obj (push x τ) = push (((D).total A).obj x) τ :=
  (P).fixed_read_push restrict diagram N A x τ
    ⟨_, record_unit T B point d models x.base x.fiber.fst.fst.fst⟩

variable (L : Row.{b,h,i,j} U)

/-- The object returned by the final comparison agrees with the reading
of the solution transported by the actual input unit. -/
theorem fixed_final_reading (x : A.Total) :
    (includeAlong ((D).evaluation A).family L.reading.inverse).obj
        (((D).reading A L.reading).obj x) =
      ((D).total A).obj (push x (L.reading.unitIso.hom.app x.base)) :=
  (fixed_reading_push T B point d models restrict diagram N A x
    (L.reading.unitIso.hom.app x.base)).symm

/-- Equation (22.4), with the transport equality for all input arrows
and the corresponding equality at the new base name. -/
theorem fixed_solutions :
    let F := (D).reading A L.reading
    F.IsEquivalence ∧
      F ⋙ Grothendieck.forget ((D).family A L.reading) =
        A.projection ⋙ L.reading.functor ∧
      (∀ (x : A.Total) (a : U) (τ : x.base ⟶ a),
        ((D).total A).obj (push x τ) = push (((D).total A).obj x) τ) ∧
      ∀ x : A.Total,
        (includeAlong ((D).evaluation A).family L.reading.inverse).obj (F.obj x) =
          ((D).total A).obj (push x (L.reading.unitIso.hom.app x.base)) :=
  ⟨((D).equivalence A L.reading).isEquivalence_functor, (D).projection A L.reading,
    fun x _ τ => fixed_reading_push T B point d models restrict diagram N A x τ,
    fixed_final_reading T B point d models restrict diagram N A L⟩

end SHIGURE.Reconstruction.Relative.RuleFamily
