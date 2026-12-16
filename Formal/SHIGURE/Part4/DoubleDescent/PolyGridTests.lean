import Formal.SHIGURE.Part4.DoubleDescent.PolyGridData

/-! # Both axes of the polynomial grid of Definition 10.4 -/

noncomputable section
namespace SHIGURE.PolyGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected PolySupport PolyBridge WholeContext.Presentation
open CoeffPairs.Nerve (DiagramRestriction)
universe u v w t a b' c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- The diagonal and triple fiber product tests on each declaration piece. -/
abbrev horizontal : ObjectProperty (Transition.Data (grid C r b K).p (grid C r b K).q) :=
  Transition.Family.valid (fun i => source C r b (K.piece i))
    (fun i => target C r b (K.piece i))
    (fun i => CoeffPairs.Nerve.valid (diagram r b (K.piece i)) C.f)

/-- The complete declaration data of Definition 10.4 on one coefficient chart. -/
def atChart (a : C.I₀) : Transition.Data (grid C r b K).r (grid C r b K).s ⥤
    (wholeContext r b (C.X a)).Raw K where
  obj A := ⟨fun i => A.obj i a, Pi.isoMk fun z => Pi.isoApp (Pi.isoApp A.iso z) a⟩
  map f := ⟨fun i => f.app i a, funext fun z => congrFun (congrFun f.comm z) a⟩

/-- Require both declaration equations on every member of the coefficient cover. -/
abbrev vertical : ObjectProperty (Transition.Data (grid C r b K).r (grid C r b K).s) :=
  fun A => ∀ a, (wholeContext r b (C.X a)).valid K ((atChart C r b K a).obj A)

/-- The two tests, the mixed square and all compatible maps in Definition 10.4. -/
abbrev Double := (grid C r b K).Checked (horizontal C r b K) (vertical C r b K)

/-- Regroup the declaration data by context without changing the local models. -/
def groupDeclarations : (∀ a, (wholeContext r b (C.X a)).Raw K) ⥤
    Transition.Data (grid C r b K).r (grid C r b K).s where
  obj A := ⟨fun i a => (A a).obj i, Pi.isoMk fun z => Pi.isoMk fun a => Pi.isoApp (A a).iso z⟩
  map f := ⟨fun i a => (f a).app i, funext fun z => funext fun a => congrFun (f a).comm z⟩

end SHIGURE.PolyGrid
