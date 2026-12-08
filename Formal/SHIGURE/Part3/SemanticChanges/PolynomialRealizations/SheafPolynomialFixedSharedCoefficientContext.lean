import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContext
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficient

/-! # Support and coefficient interchange in the original fixed polynomial fiber -/

universe u j h

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}}

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Identify the actual context action with the original ordinary row transformation. -/
private theorem ordinaryContextChange_eq {U V : D.ClosedContextFamily}
    (inside : U ≤ V) (X : Scheme.{u}) :
    polynomialChosenModeContextChange D inside X =
      Pseudofunctor.CoGrothendieck.map (ordinaryChange (chosenContextRestriction D inside)) := by
  have same := ordinary_row_coefficient_change (chosenContextRows D X) (homOfLE inside).op
  exact congrArg (fun η => Pseudofunctor.CoGrothendieck.map η) same.symm

/-- A functor into a strict fiber is determined by the whole ambient functor. -/
theorem fiberFunctor_ext {A C E : Type*} [Category* A] [Category* C] [Category* E]
    {p : C ⥤ E} {data : E} {F G : A ⥤ p.Fiber data}
    (same : F ⋙ Functor.Fiber.fiberInclusion = G ⋙ Functor.Fiber.fiberInclusion) : F = G := by
  let incl : p.Fiber data ⥤ C := Functor.Fiber.fiberInclusion
  refine CategoryTheory.Functor.ext (fun A => Subtype.ext (Functor.congr_obj same A)) ?_
  intro A B H
  apply incl.map_injective
  simpa only [Functor.map_comp, eqToHom_map] using Functor.congr_hom same H

section

variable {A B C E A' B' C' E' : Type*}
  [Category* A] [Category* B] [Category* C] [Category* E]
  [Category* A'] [Category* B'] [Category* C'] [Category* E']

/-- Paste two compositions of lifted functors with their common ambient square. -/
theorem liftCompositeSquare (iA : A ⥤ A') (iB : B ⥤ B') (iC : C ⥤ C') (iE : E ⥤ E')
    (f : A ⥤ B) (g : B ⥤ E) (h : A ⥤ C) (k : C ⥤ E)
    {f' : A' ⥤ B'} {g' : B' ⥤ E'} {h' : A' ⥤ C'} {k' : C' ⥤ E'}
    (sf : f ⋙ iB = iA ⋙ f') (sg : g ⋙ iE = iB ⋙ g')
    (sh : h ⋙ iC = iA ⋙ h') (sk : k ⋙ iE = iC ⋙ k')
    (square : f' ⋙ g' = h' ⋙ k') : (f ⋙ g) ⋙ iE = (h ⋙ k) ⋙ iE := by
  calc
    (f ⋙ g) ⋙ iE = f ⋙ (iB ⋙ g') := congrArg (fun L => f ⋙ L) sg
    _ = (iA ⋙ f') ⋙ g' := congrArg (fun L => L ⋙ g') sf
    _ = (iA ⋙ h') ⋙ k' := congrArg (fun L => iA ⋙ L) square
    _ = h ⋙ (iC ⋙ k') := congrArg (fun L => L ⋙ k') sh.symm
    _ = (h ⋙ k) ⋙ iE := congrArg (fun L => h ⋙ L) sk.symm

end

omit [IsEmpty K.Rel] [IsEmpty K.Partial] in
/-- Both orders use the same original total supported and scheme actions,
including their naturality cells on every theory and state map. -/
theorem totalCoefficient_context {U V : NamedContext D K} (inside : U ≤ V)
    {Y : Scheme.{u}} (f : Y ⟶ X) :
    polynomialChosenModeContextChange D inside.choose X ⋙ totalCoefficientChange D U.ctx f =
      totalCoefficientChange D V.ctx f ⋙ polynomialChosenModeContextChange D inside.choose Y := by
  have square : chosenContextRestriction (X := X) D inside.choose ≫ coefficientRow D U.ctx f =
      coefficientRow D V.ctx f ≫ chosenContextRestriction (X := Y) D inside.choose := by
    apply NatTrans.ext
    funext i
    apply Cat.ext
    exact polynomialChosenModeContextChange_scheme_square D inside.choose X f i.unop
  rw [ordinaryContextChange_eq D inside.choose X, ordinaryContextChange_eq D inside.choose Y,
    totalCoefficientChange_eq, totalCoefficientChange_eq]
  simp only [← Pseudofunctor.CoGrothendieck.map_comp_eq, ← ordinary_change_comp, square]

end SHIGURE.PolynomialRealizations.FixedShared
