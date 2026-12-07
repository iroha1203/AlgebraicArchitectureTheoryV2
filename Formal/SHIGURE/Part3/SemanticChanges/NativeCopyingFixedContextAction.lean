import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedChangeTransport

/-! # Supported context restriction of actual fixed Copying changes -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V W : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}

/-- A supported restriction retains the fixed quotient triangle at every
included vocabulary and for each original allowed fixed theory arrow. -/
structure FixedContextSupport (small : SharedNames D U K) (large : SharedNames D V K) where
  inside : U ≤ V
  shared : ∀ i, PreservesSharedTheoryTriangle
    (Theory.ofInterpretation (contextInterpretation (inside i))) (small i) (large i)
  retained : ∀ {i l : J} {v : i ⟶ l}, SharedTheoryArrow D large v → SharedTheoryArrow D small v

namespace FixedContextSupport

/-- The reflexive supported restriction uses the actual context interpretation. -/
def id (names : SharedNames D U K) : FixedContextSupport D names names where
  inside := le_refl U
  shared i := by
    change (names i).val.ambientHom ≫
      Theory.ofInterpretation (contextInterpretation (le_refl (U.val i))) = (names i).val.ambientHom
    simp only [contextInterpretation_id (U.val i), CategoryTheory.Category.comp_id]
  retained {_i _l _v} h := h

/-- Nested supported restrictions paste the original quotient name triangles. -/
def comp {small : SharedNames D U K} {middle : SharedNames D V K} {large : SharedNames D W K}
    (first : FixedContextSupport D middle large) (second : FixedContextSupport D small middle) :
    FixedContextSupport D small large where
  inside := second.inside.trans first.inside
  shared i := by
    let f := Theory.ofInterpretation (contextInterpretation (second.inside i))
    let g := Theory.ofInterpretation (contextInterpretation (first.inside i))
    have firstTriangle : (middle i).val.ambientHom ≫ g = (large i).val.ambientHom := first.shared i
    have secondTriangle : (small i).val.ambientHom ≫ f = (middle i).val.ambientHom := second.shared i
    calc
      _ = (small i).val.ambientHom ≫ (f ≫ g) := congrArg ((small i).val.ambientHom ≫ ·)
        (contextInterpretation_comp (first.inside i) (second.inside i))
      _ = ((small i).val.ambientHom ≫ f) ≫ g := (Category.assoc _ _ _).symm
      _ = (middle i).val.ambientHom ≫ g := congrArg (· ≫ g) secondTriangle
      _ = _ := firstTriangle
  retained {_i _l _v} h := second.retained (first.retained h)

/-- Act by the original supported declaration functor on the fixed total category. -/
abbrev functor {small : SharedNames D U K} {large : SharedNames D V K}
    (context : FixedContextSupport D small large)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) :
    FixedTotal D large data ⥤ FixedTotal D small data :=
  fixedContextTotal D context.inside context.shared (fun h => context.retained h)

/-- Restriction forgets to the same whole native context map. -/
theorem functor_forget {small : SharedNames D U K} {large : SharedNames D V K}
    (context : FixedContextSupport D small large)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) :
    functor D context data ⋙ FixedTotal.forget D small data =
      FixedTotal.forget D large data ⋙ D.copyingContextModelRestriction context.inside R :=
  FixedTotal.liftFunctor_forget D (D.copyingContextModelRestriction context.inside R)
    (fun h => contextTotal_fixedReduct_of_triangles D context.inside context.shared h)
    (fun h => ⟨context.retained h.1,
      contextTotal_fixesShared_of_triangles D context.inside context.shared h.2⟩)

end FixedContextSupport

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
