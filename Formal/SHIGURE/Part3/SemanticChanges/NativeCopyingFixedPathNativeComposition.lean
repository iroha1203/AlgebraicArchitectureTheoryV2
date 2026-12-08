import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedPathAssociativity
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCompositionAssociativity
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedCoefficientContextPaths

/-! # Three actual coefficient changes or context restrictions on the original paths -/

noncomputable section

universe u j h
namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V W Z : D.ClosedContextFamily} {R S T E : Scheme.{u}ᵒᵖ}

/-- The two orders of composing three original coefficient changes give the
same comparison on the complete raw path in every degree. -/
theorem fixedCoefficientPathsComposition_assoc (names : SharedNames D U K)
    (b : R ⟶ S) (c : S ⟶ T) (d : T ⟶ E)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    {C : SheafStructure K (Scheme.zariskiTopology.over T.unop)}
    {F : SheafStructure K (Scheme.zariskiTopology.over E.unop)}
    (hb : Copying.restrictStructure b.unop A = B)
    (hc : Copying.restrictStructure c.unop B = C)
    (hd : Copying.restrictStructure d.unop C = F) (n : ℕ) :
    let hbc := fixedCoefficientData_comp b c hb hc
    let hcd := fixedCoefficientData_comp c d hc hd
    (Functor.isoWhiskerRight (fixedCoefficientPathsComposition D names b c hb hc n)
          (fixedCoefficientPaths D names d hd n) ≪≫
        fixedCoefficientPathsComposition D names (b ≫ c) d hbc hd n) ≪≫
      eqToIso (congrArg (fun L => fixedPathsAlong D L n)
        (fixedCoefficientBetween_congr D names (Category.assoc b c d)
          (fixedCoefficientData_comp (b ≫ c) d hbc hd) (fixedCoefficientData_comp b (c ≫ d) hb hcd))) =
    Functor.associator (fixedCoefficientPaths D names b hb n) (fixedCoefficientPaths D names c hc n)
      (fixedCoefficientPaths D names d hd n) ≪≫
      Functor.isoWhiskerLeft (fixedCoefficientPaths D names b hb n)
        (fixedCoefficientPathsComposition D names c d hc hd n) ≪≫
      fixedCoefficientPathsComposition D names b (c ≫ d) hb hcd n := by
  dsimp only
  exact fixedPathsAlongComposition_assoc_of_target_eq D
    (fixedCoefficientComposition D names b c hb hc) (fixedCoefficientComposition D names c d hc hd)
    (fixedCoefficientComposition D names (b ≫ c) d _ hd)
    (fixedCoefficientComposition D names b (c ≫ d) hb _)
    (fixedCoefficientBetween_congr D names (Category.assoc b c d) _ _)
    (fixedCoefficientComposition_transport D names b c hb hc)
    (fixedCoefficientComposition_transport D names c d hc hd)
    (fixedCoefficientComposition_transport D names (b ≫ c) d _ hd)
    (fixedCoefficientComposition_transport D names b (c ≫ d) hb _) n

/-- The two orders of composing three original restrictions give the same
comparison on the complete raw path in every degree. -/
theorem fixedContextPathsComposition_assoc
    {small : SharedNames D U K} {middle : SharedNames D V K} {large : SharedNames D W K}
    {largest : SharedNames D Z K}
    (first : FixedContextSupport D large largest) (second : FixedContextSupport D middle large)
    (third : FixedContextSupport D small middle)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :
    (Functor.isoWhiskerRight (fixedContextPathsComposition D first second data n)
          (fixedContextPaths D third data n) ≪≫
        fixedContextPathsComposition D (FixedContextSupport.comp D first second) third data n) ≪≫
      eqToIso (congrArg (fun context => fixedContextPaths D context data n)
        (FixedContextSupport.comp_assoc D first second third)) =
    Functor.associator (fixedContextPaths D first data n) (fixedContextPaths D second data n)
      (fixedContextPaths D third data n) ≪≫
      Functor.isoWhiskerLeft (fixedContextPaths D first data n)
        (fixedContextPathsComposition D second third data n) ≪≫
      fixedContextPathsComposition D first (FixedContextSupport.comp D second third) data n := by
  exact fixedPathsAlongComposition_assoc_of_target_eq D
    (fixedContextComposition D first second data) (fixedContextComposition D second third data)
    (fixedContextComposition D (FixedContextSupport.comp D first second) third data)
    (fixedContextComposition D first (FixedContextSupport.comp D second third) data)
    (congrArg (fun context => FixedContextSupport.functor D context data)
      (FixedContextSupport.comp_assoc D first second third))
    (fixedContextComposition_transport D first second data)
    (fixedContextComposition_transport D second third data)
    (fixedContextComposition_transport D (FixedContextSupport.comp D first second) third data)
    (fixedContextComposition_transport D first (FixedContextSupport.comp D second third) data) n

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
