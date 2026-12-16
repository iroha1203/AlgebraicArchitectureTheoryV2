import Formal.SHIGURE.Part4.DoubleDescent.SheafGridData

/-! # Testing the two axes of the sheaf grid in Definition 10.4 -/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafCover
  SheafCover.Nerve SheafSupport SheafBridge WholeContext.Presentation
universe u v w t a b c d
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)

/-- Coefficient equations at each declaration chart, on all lifted tests. -/
abbrev horizontal : ObjectProperty (Transition.Data (grid C K).p (grid C K).q) :=
  Transition.Family.valid (pieceSource C K) (pieceTarget C K)
    (fun i => valid C (signature (K.piece i)))

/-- All declaration transitions and their squares at one open. -/
def atOpen (a : C.I₀) : Transition.Data (grid C K).r (grid C K).s ⥤
    (presentation (C.X a) P).Raw K where
  obj A := ⟨fun i => A.obj i a, Pi.isoMk fun z => Pi.isoApp (Pi.isoApp A.iso z) a⟩
  map f := ⟨fun i => f.app i a, funext fun z => congrFun (congrFun f.comm z) a⟩

/-- Declaration equations at each member of the open cover. -/
abbrev vertical : ObjectProperty (Transition.Data (grid C K).r (grid C K).s) :=
  fun A => ∀ a, (presentation (C.X a) P).valid K ((atOpen C K a).obj A)

/-- Both equations with the mixed square and every compatible structure map. -/
abbrev Double := (grid C K).Checked (horizontal C K) (vertical C K)

/-- Regroup the declaration data over opens without changing any chart. -/
def groupDeclarations : (∀ a, (presentation (C.X a) P).Raw K) ⥤
    Transition.Data (grid C K).r (grid C K).s where
  obj A := ⟨fun i a => (A a).obj i, Pi.isoMk fun z => Pi.isoMk fun a => Pi.isoApp (A a).iso z⟩
  map f := ⟨fun i a => (f a).app i, funext fun z => funext fun a => congrFun (f a).comm z⟩

end SHIGURE.SheafGrid
