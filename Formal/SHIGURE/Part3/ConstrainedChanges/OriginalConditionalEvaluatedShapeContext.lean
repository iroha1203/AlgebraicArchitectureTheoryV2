import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalEvaluatedPresentationCounit
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalEvaluatedStrictShapeContextSquare

/-! # The mixed shape square on the original conditional strict pair -/

universe b hb h₀ c₀ h₁ c₁ c₂ c₃ c₄ c₅ hv sv hu su hv' sv' hu' su' h c d z hs cs ht ct
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type b} [Category.{hb} B]

section JointDisplay
variable {P : Pseudofunctor (LocallyDiscrete B) Cat.{h,c}}
  {E : B ⥤ Type d} {W : B ⥤ Type z}
  (evaluation : FamilyComparison P (discreteValueFamily E))
  (selector : FamilyComparison (discreteValueFamily W) (discreteValueFamily E))
  (S : B → Cat.{hs,cs}) (present : ∀ a, S a ≌ P.obj (.mk a))

/-- Use the discrete evaluation and selector families of Construction 8.8 to retain the chosen
witness throughout a change of presentation. -/
private abbrev evaluatedFamily := twoPullbackFamily P (discreteValueFamily W)
  (discreteValueFamily E) evaluation selector

/-- Pull the selector back along evaluation in the supplied presentation to model the conditional
fiber of Construction 8.8. -/
private abbrev evaluatedDisplay (a : B) :=
  Cat.of (CategoricalPullback ((present a).functor ⋙ evaluation.app a) (selector.app a))

/-- Lift the given fiber equivalence through the selector pullback to change presentations while
keeping the witness of Construction 8.8. -/
private def evaluatedPresentation (a : B) :
    (evaluatedDisplay evaluation selector S present a : Type _) ≌
      (evaluatedFamily evaluation selector).obj (.mk a) :=
  nativeJointEvaluatedPresentation (present a) (evaluation.app a) (selector.app a)

variable (T : B → Cat.{ht,ct}) (restrict : ∀ a, T a ≌ P.obj (.mk a))

/-- Restrict the same original evaluated record and selector to its new display. -/
def originalJointEvaluatedDisplayChange :=
  (equivalentFiberEvaluation (evaluatedFamily evaluation selector)
    (evaluatedDisplay evaluation selector S present)
    (evaluatedPresentation evaluation selector S present)).comp
  (equivalentFiberRestoration (evaluatedFamily evaluation selector)
    (evaluatedDisplay evaluation selector T restrict)
    (evaluatedPresentation evaluation selector T restrict))

end JointDisplay

variable {PV : Pseudofunctor (LocallyDiscrete B) Cat.{h₀,c₀}}
  {PU : Pseudofunctor (LocallyDiscrete B) Cat.{h₁,c₁}}
  (endpoint : FamilyComparison PV PU)
  (EV : B ⥤ Type c₂) (EU : B ⥤ Type c₃)
  (WV : B ⥤ Type c₄) (WU : B ⥤ Type c₅)
  (evaluationV : FamilyComparison PV (discreteValueFamily EV))
  (evaluationU : FamilyComparison PU (discreteValueFamily EU))
  (values : ∀ a, EV.obj a → EU.obj a)
  (valuesNatural : ∀ {a b : B} (f : a ⟶ b) x,
    values b (EV.map f x) = EU.map f (values a x))
  (witnesses : ∀ a, WV.obj a → WU.obj a)
  (witnessesNatural : ∀ {a b : B} (f : a ⟶ b) x,
    witnesses b (WV.map f x) = WU.map f (witnesses a x))
  (selectV : ∀ a, WV.obj a → EV.obj a)
  (selectVNatural : ∀ {a b : B} (f : a ⟶ b) x,
    selectV b (WV.map f x) = EV.map f (selectV a x))
  (selectU : ∀ a, WU.obj a → EU.obj a)
  (selectUNatural : ∀ {a b : B} (f : a ⟶ b) x,
    selectU b (WU.map f x) = EU.map f (selectU a x))
  (evaluationSquare : ∀ a, evaluationV.app a ⋙ (nativeDiscreteJointMap values valuesNatural).app a ≅
    endpoint.app a ⋙ evaluationU.app a)
  (selectionSquare : ∀ a,
    (nativeDiscreteJointMap selectV selectVNatural).app a ⋙
    (nativeDiscreteJointMap values valuesNatural).app a ≅
      (nativeDiscreteJointMap witnesses witnessesNatural).app a ⋙ (nativeDiscreteJointMap selectU selectUNatural).app a)

variable (SV : B → Cat.{hv,sv}) (SU : B → Cat.{hu,su})
  (presentV : ∀ a, SV a ≌ PV.obj ⟨a⟩) (presentU : ∀ a, SU a ≌ PU.obj ⟨a⟩)
  (SV' : B → Cat.{hv',sv'}) (SU' : B → Cat.{hu',su'})
  (presentV' : ∀ a, SV' a ≌ PV.obj ⟨a⟩) (presentU' : ∀ a, SU' a ≌ PU.obj ⟨a⟩)

/-- Use the evaluation and selection squares to compare the original and strict transports of
Corollary 8.9. -/
private abbrev originalPair :=
  originalConditionalStrictPair endpoint EV EU WV WU evaluationV evaluationU
    values valuesNatural witnesses witnessesNatural selectV selectVNatural selectU selectUNatural
    evaluationSquare selectionSquare

/-- Change the source presentation using its two equivalences while keeping the given natural
selector of Construction 8.8. -/
private abbrev sourceShape :=
  originalJointEvaluatedDisplayChange evaluationV (nativeDiscreteJointMap selectV selectVNatural)
    SV presentV SV' presentV'

/-- Use the two target equivalences and target selector to compare the conditional displays after
restriction in Corollary 8.9. -/
private abbrev targetShape :=
  originalJointEvaluatedDisplayChange evaluationU (nativeDiscreteJointMap selectU selectUNatural)
    SU presentU SU' presentU'

include endpoint valuesNatural witnessesNatural selectVNatural selectUNatural
  evaluationSquare selectionSquare presentV presentU presentV' presentU' in
/-- Shape before or after the actual strict native comparison gives the same
original evaluated comparison up to its canonical presentation counits.
The native input supplies the existing coefficient/context comparison. Both strictifications
use the indicated fixed diagram inclusions and the same original evaluation and selector squares.
-/
def originalConditionalEvaluatedShapeContextCell (a : B) :
    ((sourceShape EV WV evaluationV selectV selectVNatural SV presentV SV' presentV').comp
      (originalPair endpoint EV EU WV WU evaluationV evaluationU values valuesNatural witnesses
        witnessesNatural selectV selectVNatural selectU selectUNatural evaluationSquare selectionSquare
        SV' SU' presentV' presentU').2).app a ≅
    (((originalPair endpoint EV EU WV WU evaluationV evaluationU values valuesNatural witnesses
      witnessesNatural selectV selectVNatural selectU selectUNatural evaluationSquare selectionSquare
      SV SU presentV presentU).2).comp
      (targetShape EU WU evaluationU selectU selectUNatural SU presentU SU' presentU')).app a :=
  originalStrictShapeContextSquare
    (originalPair endpoint EV EU WV WU evaluationV evaluationU values valuesNatural witnesses
      witnessesNatural selectV selectVNatural selectU selectUNatural evaluationSquare selectionSquare
      SV SU presentV presentU).1
    (evaluatedDisplay evaluationV (nativeDiscreteJointMap selectV selectVNatural) SV presentV)
    (evaluatedDisplay evaluationV (nativeDiscreteJointMap selectV selectVNatural) SV' presentV')
    (evaluatedDisplay evaluationU (nativeDiscreteJointMap selectU selectUNatural) SU presentU)
    (evaluatedDisplay evaluationU (nativeDiscreteJointMap selectU selectUNatural) SU' presentU')
    (evaluatedPresentation evaluationV (nativeDiscreteJointMap selectV selectVNatural) SV presentV)
    (evaluatedPresentation evaluationV (nativeDiscreteJointMap selectV selectVNatural) SV' presentV')
    (evaluatedPresentation evaluationU (nativeDiscreteJointMap selectU selectUNatural) SU presentU)
    (evaluatedPresentation evaluationU (nativeDiscreteJointMap selectU selectUNatural) SU' presentU') a

/-- Apply the source presentation change before the strict comparison induced by the evaluation and
selection squares of Corollary 8.9. -/
private abbrev originalSourceThenContext :=
  (sourceShape EV WV evaluationV selectV selectVNatural SV presentV SV' presentV').comp
    (originalPair endpoint EV EU WV WU evaluationV evaluationU values valuesNatural witnesses
      witnessesNatural selectV selectVNatural selectU selectUNatural evaluationSquare selectionSquare
      SV' SU' presentV' presentU').2

/-- Apply the original strict comparison before changing the target presentation to test the other
order in Corollary 8.9. -/
private abbrev originalContextThenTarget :=
  ((originalPair endpoint EV EU WV WU evaluationV evaluationU values valuesNatural witnesses
    witnessesNatural selectV selectVNatural selectU selectUNatural evaluationSquare selectionSquare
    SV SU presentV presentU).2).comp
    (targetShape EU WU evaluationU selectU selectUNatural SU presentU SU' presentU')

/-- Use the source presentation equivalences to transport the conditional family of Construction 8.8
at the start of the square. -/
private abbrev originalSourceDisplay :=
  equivalentFiberFamily (evaluatedFamily evaluationV (nativeDiscreteJointMap selectV selectVNatural))
    (evaluatedDisplay evaluationV (nativeDiscreteJointMap selectV selectVNatural) SV presentV)
    (evaluatedPresentation evaluationV (nativeDiscreteJointMap selectV selectVNatural) SV presentV)

/-- Transport the conditional family of Construction 8.8 to the new target presentation to compare
both routes on coefficient arrows. -/
private abbrev originalTargetDisplay :=
  equivalentFiberFamily (evaluatedFamily evaluationU (nativeDiscreteJointMap selectU selectUNatural))
    (evaluatedDisplay evaluationU (nativeDiscreteJointMap selectU selectUNatural) SU' presentU')
    (evaluatedPresentation evaluationU (nativeDiscreteJointMap selectU selectUNatural) SU' presentU')

/-- Use the two selector-compatible presentations on each side of Corollary 8.9 to test coefficient
naturality of the mixed square. -/
private abbrev originalDisplaySquare :=
  originalConditionalEvaluatedShapeContextCell endpoint EV EU WV WU evaluationV evaluationU
    values valuesNatural witnesses witnessesNatural selectV selectVNatural selectU selectUNatural
    evaluationSquare selectionSquare SV SU presentV presentU SV' SU' presentV' presentU'

/-- The mixed comparison is natural along every original coefficient map
for the actual source and target strict evaluated display. -/
theorem originalConditionalEvaluatedShapeContextCell_naturality {a b : B} (f : a ⟶ b)
    (x : (originalSourceDisplay EV WV evaluationV selectV selectVNatural SV presentV).obj (.mk a)) :
    ((originalSourceThenContext endpoint EV EU WV WU evaluationV evaluationU values valuesNatural
      witnesses witnessesNatural selectV selectVNatural selectU selectUNatural evaluationSquare
      selectionSquare SV presentV SV' SU' presentV' presentU').naturality f).hom.app x ≫
      ((originalTargetDisplay EU WU evaluationU selectU selectUNatural SU' presentU').map f.toLoc).toFunctor.map
        ((originalDisplaySquare endpoint EV EU WV WU evaluationV evaluationU values valuesNatural
          witnesses witnessesNatural selectV selectVNatural selectU selectUNatural evaluationSquare
          selectionSquare SV SU presentV presentU SV' SU' presentV' presentU' a).hom.app x) =
    (originalDisplaySquare endpoint EV EU WV WU evaluationV evaluationU values valuesNatural
      witnesses witnessesNatural selectV selectVNatural selectU selectUNatural evaluationSquare
      selectionSquare SV SU presentV presentU SV' SU' presentV' presentU' b).hom.app
        (((originalSourceDisplay EV WV evaluationV selectV selectVNatural SV presentV).map f.toLoc).toFunctor.obj x) ≫
      ((originalContextThenTarget endpoint EV EU WV WU evaluationV evaluationU values valuesNatural
        witnesses witnessesNatural selectV selectVNatural selectU selectUNatural evaluationSquare
        selectionSquare SV SU presentV presentU SU' presentU').naturality f).hom.app x :=
  originalStrictShapeContextSquare_naturality
    (originalPair endpoint EV EU WV WU evaluationV evaluationU values valuesNatural witnesses
      witnessesNatural selectV selectVNatural selectU selectUNatural evaluationSquare selectionSquare
      SV SU presentV presentU).1
    (evaluatedDisplay evaluationV (nativeDiscreteJointMap selectV selectVNatural) SV presentV)
    (evaluatedDisplay evaluationV (nativeDiscreteJointMap selectV selectVNatural) SV' presentV')
    (evaluatedDisplay evaluationU (nativeDiscreteJointMap selectU selectUNatural) SU presentU)
    (evaluatedDisplay evaluationU (nativeDiscreteJointMap selectU selectUNatural) SU' presentU')
    (evaluatedPresentation evaluationV (nativeDiscreteJointMap selectV selectVNatural) SV presentV)
    (evaluatedPresentation evaluationV (nativeDiscreteJointMap selectV selectVNatural) SV' presentV')
    (evaluatedPresentation evaluationU (nativeDiscreteJointMap selectU selectUNatural) SU presentU)
    (evaluatedPresentation evaluationU (nativeDiscreteJointMap selectU selectUNatural) SU' presentU') f x

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
end
