import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramJointCellCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalJointTransportCore

/-! # Coefficient naturality of the original evaluated presentation counit -/

section

universe b hb p hp u v q hq d hd
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type b} [Category.{hb} B]
  {P : Pseudofunctor (LocallyDiscrete B) Cat.{hp,p}}
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  {Q : Pseudofunctor (LocallyDiscrete B) Cat.{hq,q}}
  (D : B → Cat.{hd,d}) (e : ∀ S, (D S : Type _) ≌ (F.obj (.mk S) : Type _))
  (before : FamilyComparison P F) (after : FamilyComparison F Q)

/-- Compose restoration with evaluation from the given fiber equivalences to apply the presentation
counit in Theorem 8.12. -/
private abbrev originalPresentationComposite :=
  (equivalentFiberRestoration F D e).comp (equivalentFiberEvaluation F D e)

/-- Pasting two original display changes cancels their common presentation
at exactly the same original evaluated record. -/
def originalEvaluatedPresentationCounit (S : B) :
    ((before.comp (originalPresentationComposite F D e)).comp after).app S ≅
      ((before.comp (FamilyComparison.identity F)).comp after).app S :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (before.app S) (e S).counitIso) (after.app S)

/-- This same cancellation is a coefficient modification, by the existing
original reader counit and both genuine input family comparisons. -/
theorem originalEvaluatedPresentationCounit_naturality {S T : B} (f : S ⟶ T)
    (x : P.obj (.mk S)) :
    (((before.comp (originalPresentationComposite F D e)).comp after).naturality f).hom.app x ≫
        (Q.map f.toLoc).toFunctor.map
          ((originalEvaluatedPresentationCounit F D e before after S).hom.app x) =
      (originalEvaluatedPresentationCounit F D e before after T).hom.app
          ((P.map f.toLoc).toFunctor.obj x) ≫
        (((before.comp (FamilyComparison.identity F)).comp after).naturality f).hom.app x :=
  originalDiagramCell_whiskerRight
    (before.comp (originalPresentationComposite F D e))
    (before.comp (FamilyComparison.identity F)) after
    (fun S => Functor.isoWhiskerLeft (before.app S) (e S).counitIso)
    (fun {_ _} g y => originalDiagramCell_whiskerLeft before
      (originalPresentationComposite F D e) (FamilyComparison.identity F)
      (fun S => (e S).counitIso) (fun {_ _} h z =>
        originalDiagramReaderCounit_naturality F D e h z) g y) f x

end SHIGURE.ConstrainedChanges
end

end

/-! # Identity of the evaluated coefficient and context graph across strict displays -/

section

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

end
