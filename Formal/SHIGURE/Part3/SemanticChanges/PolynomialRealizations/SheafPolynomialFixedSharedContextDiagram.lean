import Formal.SHIGURE.Part3.SemanticChanges.NativeSetContextRowTransportCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientFixedContext

/-! # The original fixed polynomial total categories along all supported contexts
## Implementation notes

Construct the strict context functor and its single-coefficient naturality at
abstract category types. Pointwise statements alone would leave the squares
for arbitrary inclusions unconnected. The specialization uses the original
strict fixed fiber from Construction 7.5.
-/

universe u j h c v

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open SheafContextFamilies NativeSetFixedTheory

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {X Y : Scheme.{u}}

/-- The original context action is the strict total map of its original row. -/
private theorem contextChange_eq_strict {U V : D.ClosedContextFamily} (f : U ≤ V) :
    polynomialChosenModeContextChange D f X =
      StrictSetRowTransport.total (chosenContextRestriction (X := X) D f) := rfl

/-- Comparing composite lifts uses their original forgetful squares. -/
private theorem pasteForget {A B C E F G : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E] [Category* F] [Category* G]
    (iA : A ⥤ E) (iB : B ⥤ F) (iC : C ⥤ G)
    (f : A ⥤ B) (g : B ⥤ C) (f' : E ⥤ F) (g' : F ⥤ G)
    (s : f ⋙ iB = iA ⋙ f') (t : g ⋙ iC = iB ⋙ g') :
    (f ⋙ g) ⋙ iC = iA ⋙ (f' ⋙ g') :=
  (congrArg (fun L => f ⋙ L) t).trans (congrArg (fun L => L ⋙ g') s)

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]

/-- The original supported restriction is the identity at a context. -/
theorem restrictTotal_id (U : NamedContext D K) (data : SharedModels X K) :
    restrictTotal D (data := data) (le_refl U) = 𝟭 (FixedTotal D U data) := by
  let incl : FixedTotal D U data ⥤ TotalCategory (chosenModels D U.ctx X).toPseudoFunctor' :=
    Functor.Fiber.fiberInclusion
  have ambient : polynomialChosenModeContextChange D (le_refl U.ctx) X =
      𝟭 (TotalCategory (chosenModels D U.ctx X).toPseudoFunctor') := by
    rw [contextChange_eq_strict, chosenContextRestriction_id, StrictSetRowTransport.total_id]
  exact fiberFunctor_ext ((restrictTotal_forget_eq D (le_refl U) data).trans
    ((congrArg (fun L => incl ⋙ L) ambient).trans
      ((Functor.comp_id incl).trans (Functor.id_comp incl).symm)))

/-- Successive supported restrictions are the original direct restriction. -/
theorem restrictTotal_comp {U V W : NamedContext D K} (f : U ≤ V) (g : V ≤ W)
    (data : SharedModels X K) :
    restrictTotal D (data := data) g ⋙ restrictTotal D (data := data) f =
      restrictTotal D (data := data) (f.trans g) := by
  let inclW : FixedTotal D W data ⥤ TotalCategory (chosenModels D W.ctx X).toPseudoFunctor' :=
    Functor.Fiber.fiberInclusion
  let inclV : FixedTotal D V data ⥤ TotalCategory (chosenModels D V.ctx X).toPseudoFunctor' :=
    Functor.Fiber.fiberInclusion
  let inclU : FixedTotal D U data ⥤ TotalCategory (chosenModels D U.ctx X).toPseudoFunctor' :=
    Functor.Fiber.fiberInclusion
  have ambient :
      polynomialChosenModeContextChange D g.choose X ⋙ polynomialChosenModeContextChange D f.choose X =
      polynomialChosenModeContextChange D (f.trans g).choose X := by
    rw [contextChange_eq_strict, contextChange_eq_strict, contextChange_eq_strict,
      ← StrictSetRowTransport.total_comp, chosenContextRestriction_comp]
  exact fiberFunctor_ext ((pasteForget inclW inclV inclU
    (restrictTotal D (data := data) g) (restrictTotal D (data := data) f)
    (polynomialChosenModeContextChange D g.choose X) (polynomialChosenModeContextChange D f.choose X)
    (restrictTotal_forget_eq D g data) (restrictTotal_forget_eq D f data)).trans
    ((congrArg (fun L => inclW ⋙ L) ambient).trans (restrictTotal_forget_eq D (f.trans g) data).symm))

/-- The strict restriction data of a Cat-valued diagram on a preorder. -/
private structure ContextDiagram (P : Type*) [Preorder P] where
  fiber : P → Cat.{v,c}
  restrict : ∀ {U V}, U ≤ V → fiber V ⥤ fiber U
  unit : ∀ U, restrict (le_refl U) = 𝟭 (fiber U)
  comp : ∀ {U V W} (f : U ≤ V) (g : V ≤ W), restrict g ⋙ restrict f = restrict (f.trans g)

/-- Assemble strict restrictions by proof irrelevance of the inclusions in a preorder. -/
private def ContextDiagram.functor {P : Type*} [Preorder P] (F : ContextDiagram P) :
    Pᵒᵖ ⥤ Cat.{v,c} where
  obj U := F.fiber U.unop
  map f := (F.restrict (leOfHom f.unop)).toCatHom
  map_id U := Cat.ext (F.unit U.unop)
  map_comp f g := Cat.ext (F.comp (leOfHom g.unop) (leOfHom f.unop)).symm

/-- Assemble naturality in the context diagram from the actual commuting squares of functors. -/
private def ContextDiagram.transform {P : Type*} [Preorder P] (F G : ContextDiagram P)
    (app : ∀ U, F.fiber U ⥤ G.fiber U)
    (square : ∀ {U V} (inside : U ≤ V),
      F.restrict inside ⋙ app U = app V ⋙ G.restrict inside) :
    F.functor ⟶ G.functor where
  app U := (app U.unop).toCatHom
  naturality {_ _} e := Cat.ext (square (leOfHom e.unop))

/-- The original fixed categories and their exact supported restrictions. -/
private def fixedContextDiagram (data : SharedModels X K) : ContextDiagram (NamedContext D K) where
  fiber U := Cat.of (FixedTotal D U data)
  restrict inside := restrictTotal D (data := data) inside
  unit U := restrictTotal_id D U data
  comp f g := restrictTotal_comp D f g data

/-- All original supported contexts act on the same prescribed shared structure. -/
def fixedContextTotals (data : SharedModels X K) : (NamedContext D K)ᵒᵖ ⥤ Cat :=
  (fixedContextDiagram D data).functor

/-- Original scheme pullback is natural for the entire supported context diagram. -/
def fixedContextCoefficients (f : Y ⟶ X) (data : SharedModels X K) :
    fixedContextTotals D data ⟶ fixedContextTotals D ((SharedModels.pullback f).obj data) :=
  ContextDiagram.transform (fixedContextDiagram D data)
    (fixedContextDiagram D ((SharedModels.pullback f).obj data))
    (fun U => coefficientTotal D U f data) (fun inside => coefficientTotal_context D inside f data)

end SHIGURE.PolynomialRealizations.FixedShared
