import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalJointTransportCore

/-! # Identity of the evaluated coefficient and context graph across strict displays -/

universe b hb h₀ c₀ h₁ c₁ c₂ c₃ c₄ c₅ hv sv hu su hv' sv' hu' su'
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type b} [Category.{hb} B]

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

/-- Changing the strict diagrams leaves the whole evaluated groupoid graph
literally the same, on both coefficients and the original context comparison. -/
theorem originalConditionalStrictPair_sameGraph :
    (originalConditionalStrictPair endpoint EV EU WV WU evaluationV evaluationU
      values valuesNatural witnesses witnessesNatural selectV selectVNatural selectU selectUNatural
      evaluationSquare selectionSquare SV SU presentV presentU).1 =
    (originalConditionalStrictPair endpoint EV EU WV WU evaluationV evaluationU
      values valuesNatural witnesses witnessesNatural selectV selectVNatural selectU selectUNatural
      evaluationSquare selectionSquare SV' SU' presentV' presentU').1 :=
  rfl

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
end
