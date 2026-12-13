import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedTotalCategory

/-! # Reading the original Copying identity and composite on every section -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory DeclarationContext

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}

/-- The original sort translation is read through the actual selected quotient functor. -/
abbrev horizontalSort {i l : J} (f : i ⟶ l) :
    (Selected.theory (U.val i)).signature.SortType → (Selected.theory (U.val l)).signature.SortType :=
  Theory.sortMap ((D.restrictedTheoryFunctor U.val U.property).map f)

/-- The original identity interpretation retains the input sort. -/
theorem horizontalSort_id (i : J) (s : (Selected.theory (U.val i)).signature.SortType) :
    horizontalSort D (𝟙 i) s = s :=
  congrFun ((congrArg Theory.sortMap ((D.restrictedTheoryFunctor U.val U.property).map_id i)).trans
    (Theory.sortMap_id _)) s

/-- The original composite interpretation acts by successive translation of its sort. -/
theorem horizontalSort_comp {i l m : J} (f : i ⟶ l) (g : l ⟶ m)
    (s : (Selected.theory (U.val i)).signature.SortType) :
    horizontalSort D (f ≫ g) s = horizontalSort D g (horizontalSort D f s) :=
  congrFun ((congrArg Theory.sortMap ((D.restrictedTheoryFunctor U.val U.property).map_comp f g)).trans
    (Theory.sortMap_comp _ _)) s

variable {A B C : TotalCategory (D.copyingModels U R).toPseudoFunctor'}

/-- Read the actual native map on an original source section into the
original target sheaf at the translated sort. -/
abbrev horizontalSection (f : A ⟶ B)
    (s : (Selected.theory (U.val A.base)).signature.SortType) (Q : (Over R.unop)ᵒᵖ)
    (x : (A.fiber.obj.carrier s).val.obj Q) :
    (B.fiber.obj.carrier (horizontalSort D f.base s)).val.obj Q :=
  (f.fiber.hom.onSort s).val.app Q x

/-- Compute the map induced by model equality as a cast on each section to simplify the unit and
composite of Setting 7.1. -/
private theorem modelEqSection {T : Theory.{u}} {X : Scheme.{u}} {M N : Models T X}
    (e : M = N) (s : T.signature.SortType) (Q : (Over X)ᵒᵖ)
    (x : (M.obj.carrier s).val.obj Q) :
    ((eqToHom e).hom.onSort s).val.app Q x =
      cast (congrArg (fun P : Models T X => (P.obj.carrier s).val.obj Q) e) x := by
  cases e
  rfl

/-- The original η gives the identity on every section of every carrier. -/
theorem horizontalSection_id (A : TotalCategory (D.copyingModels U R).toPseudoFunctor')
    (s : (Selected.theory (U.val A.base)).signature.SortType) (Q : (Over R.unop)ᵒᵖ)
    (x : (A.fiber.obj.carrier s).val.obj Q) :
    cast (congrArg (fun t => (A.fiber.obj.carrier t).val.obj Q) (horizontalSort_id D A.base s))
      (horizontalSection D (𝟙 A) s Q x) = x := by
  let F := D.copyingModels U R
  let p := (F.map_id (op A.base)).symm
  let e := congrArg (fun G : F.obj (op A.base) ⟶ F.obj (op A.base) =>
    G.toFunctor.obj A.fiber) p
  have unit : (𝟙 A : A ⟶ A).fiber = eqToHom e :=
    strictTotalId_fiber F A
  unfold horizontalSection
  rw [unit, modelEqSection, cast_cast, cast_eq]

/-- Inclusion of a native fiber map into the total row retains its original
action on sections, after the theory-unit sort identification. -/
theorem horizontalSection_include (i : J)
    {M N : Models (Selected.theory (U.val i)) R.unop} (f : M ⟶ N)
    (s : (Selected.theory (U.val i)).signature.SortType) (Q : (Over R.unop)ᵒᵖ)
    (x : (M.obj.carrier s).val.obj Q) :
    cast (congrArg (fun t => (N.obj.carrier t).val.obj Q) (horizontalSort_id D i s))
      (horizontalSection D ((Pseudofunctor.CoGrothendieck.ι
        (D.copyingModels U R).toPseudoFunctor' i).map f) s Q x) =
      (f.hom.onSort s).val.app Q x :=
  horizontalSection_id D (⟨i, N⟩ : TotalCategory (D.copyingModels U R).toPseudoFunctor') s Q
    ((f.hom.onSort s).val.app Q x)

/-- On each actual test section the original κ contributes only the
canonical sort transport. The second H is evaluated at the translated sort. -/
theorem horizontalSection_comp (f : A ⟶ B) (g : B ⟶ C)
    (s : (Selected.theory (U.val A.base)).signature.SortType) (Q : (Over R.unop)ᵒᵖ)
    (x : (A.fiber.obj.carrier s).val.obj Q) :
    cast (congrArg (fun t => (C.fiber.obj.carrier t).val.obj Q)
      (horizontalSort_comp D f.base g.base s))
      (horizontalSection D (f ≫ g) s Q x) =
      horizontalSection D g (horizontalSort D f.base s) Q (horizontalSection D f s Q x) := by
  let F := D.copyingModels U R
  let p := (F.map_comp g.base.op f.base.op).symm
  let e := congrArg (fun G : F.obj (op C.base) ⟶ F.obj (op A.base) =>
    G.toFunctor.obj C.fiber) p
  have native := strictTotalComp_fiber F f g
  change cast (congrArg (fun t => (C.fiber.obj.carrier t).val.obj Q)
      (horizontalSort_comp D f.base g.base s))
      (((f ≫ g).fiber.hom.onSort s).val.app Q x) = _
  rw [native]
  change cast _
      (((eqToHom e).hom.onSort s).val.app Q
        (horizontalSection D g (horizontalSort D f.base s) Q (horizontalSection D f s Q x))) = _
  rw [modelEqSection, cast_cast, cast_eq]

/-- Noninjectivity on a native carrier section rules out an isomorphism
of the original whole theory-changing arrow. -/
theorem horizontal_notIso_of_section_noninjective (f : A ⟶ B)
    (s : (Selected.theory (U.val A.base)).signature.SortType) (Q : (Over R.unop)ᵒᵖ)
    (noninjective : ¬ Function.Injective (horizontalSection D f s Q)) : ¬ IsIso f := by
  intro iso
  letI : IsIso f := iso
  let E := TotalEndpointIso.ofIso (asIso f)
  have readout : E.stateIso.hom = f.fiber := TotalEndpointIso.ofIso_stateIso_hom (asIso f)
  have left : Function.LeftInverse (fun y => (E.stateIso.inv.hom.onSort s).val.app Q y)
      (horizontalSection D f s Q) := by
    intro x
    have h := congrArg (fun g : A.fiber ⟶ A.fiber => (g.hom.onSort s).val.app Q x)
      E.stateIso.hom_inv_id
    change (E.stateIso.inv.hom.onSort s).val.app Q ((E.stateIso.hom.hom.onSort s).val.app Q x) = x at h
    rw [readout] at h
    exact h
  exact noninjective left.injective

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
