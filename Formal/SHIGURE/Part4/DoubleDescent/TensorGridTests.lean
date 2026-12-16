import Formal.SHIGURE.Part4.DoubleDescent.TensorGridData

/-! # Both axes of the tensor grid of Definition 10.4 -/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorAxis TensorBridge WholeContext.Presentation
open DomainCover.Nerve (flat_fst flat_snd)
attribute [local instance] flat_fst flat_snd flat_member
universe u v w t a b c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- The diagonal and triple fiber product tests on each declaration piece. -/
abbrev horizontal : ObjectProperty (Transition.Data (grid C K).p (grid C K).q) :=
  Transition.Family.valid (fun i => source C (K.piece i))
    (fun i => target C (K.piece i))
    (fun i => DomainCover.Nerve.coherent (signature (K.piece i)) C)

/-- The complete declaration data of Definition 10.4 on one coefficient chart. -/
def atChart (a : C.I₀) : Transition.Data (grid C K).r (grid C K).s ⥤
    (retainedContext (C.X a) P).Raw K where
  obj A := ⟨fun i => A.obj i a, Pi.isoMk fun z => Pi.isoApp (Pi.isoApp A.iso z) a⟩
  map f := ⟨fun i => f.app i a, funext fun z => congrFun (congrFun f.comm z) a⟩

/-- Require both declaration equations on every member of the coefficient cover. -/
abbrev vertical : ObjectProperty (Transition.Data (grid C K).r (grid C K).s) :=
  fun A => ∀ a, (retainedContext (C.X a) P).valid K ((atChart C K a).obj A)

/-- The two tests, the mixed square and all compatible maps in Definition 10.4. -/
abbrev Double := (grid C K).Checked (horizontal C K) (vertical C K)

/-- Regroup the declaration data by context without changing the local models. -/
def groupDeclarations : (∀ a, (retainedContext (C.X a) P).Raw K) ⥤
    Transition.Data (grid C K).r (grid C K).s where
  obj A := ⟨fun i a => (A a).obj i, Pi.isoMk fun z => Pi.isoMk fun a => Pi.isoApp (A a).iso z⟩
  map f := ⟨fun i a => (f a).app i, funext fun z => funext fun a => congrFun (f a).comm z⟩

end SHIGURE.TensorGrid
