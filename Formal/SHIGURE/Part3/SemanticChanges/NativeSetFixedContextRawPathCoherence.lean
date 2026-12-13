import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveWitnessTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedContextEvaluationCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedContextNerveCoherence

/-! # The original raw Set paths along all nested named contexts -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory.NamedContext
open CategoryTheory Opposite SetTheory SHIGURE.ConstrainedChanges

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {S : ChosenInterpretations.{u} J} (D : Structure K)
  {U V W : (NamedContext S K)ᵒᵖ}

/-- The total context transport is the existing strict fixed model-row action. -/
abbrev totalTransport (f : U ⟶ V) :
    TotalCategory (semantics U.unop.theoryIndex D) ⥤
      TotalCategory (semantics V.unop.theoryIndex D) :=
  StrictSetRowTransport.total ((modelRows D).map f)

/-- The strict raw diagram's map, with its original source and target exposed. -/
abbrev pathRawGroupoidMap (f : U ⟶ V) :
    RawGroupoid U.unop.theoryIndex D ⥤ RawGroupoid V.unop.theoryIndex D :=
  StrictObjectReindexing.lift (evaluatedObjects D U.unop) (evaluatedObjects D V.unop)
    (mapChanges (totalTransport D f))

/-- The whole raw change transport has its existing strict evaluation square. -/
def pathEdgeEvaluation (f : U ⟶ V) :
    pathRawGroupoidMap D f ⋙ rawEvaluation V.unop.theoryIndex D ≅
      rawEvaluation U.unop.theoryIndex D ⋙ mapChanges (totalTransport D f) :=
  eqToIso (StrictObjectReindexing.eval_lift (evaluatedObjects D U.unop)
    (evaluatedObjects D V.unop) (mapChanges (totalTransport D f)))

/-- Transport every original edge, vertex, and comparison in a raw path of any length. -/
def contextPathTransport (f : U ⟶ V) (n : ℕ) :
    RawPaths U.unop.theoryIndex D n ⥤ RawPaths V.unop.theoryIndex D n :=
  generalPathMap (rawEvaluation U.unop.theoryIndex D) (rawEvaluation V.unop.theoryIndex D)
    (totalTransport D f) (pathRawGroupoidMap D f) (pathEdgeEvaluation D f) n

/-- The chosen evaluation equivalence of original paths at the given context. -/
abbrev contextPathEvaluation (U : (NamedContext S K)ᵒᵖ) (n : ℕ) :=
  (rawPathsEquivalence U.unop.theoryIndex D n).functor

/-- Derive full faithfulness from evaluation at each named context to lift the nerve unit and
compositor of Theorem 7.7 to raw paths. -/
private def contextPathEvaluationFull (U : (NamedContext S K)ᵒᵖ) (n : ℕ) :
    (contextPathEvaluation D U n).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (contextPathEvaluation D U n)

/-- The original path comparison evaluates to the actual transported chain in each context. -/
def contextPathNaturality (f : U ⟶ V) (n : ℕ) :
    contextPathTransport D f n ⋙ contextPathEvaluation D V n ≅
      contextPathEvaluation D U n ⋙ ((nerveRows D n).map f).toFunctor := by
  show contextPathTransport D f n ⋙ (rawPathsEquivalence V.unop.theoryIndex D n).functor ≅
    (rawPathsEquivalence U.unop.theoryIndex D n).functor ⋙ changeNerveMap (totalTransport D f) n
  rw [rawPathsEquivalence_functor, rawPathsEquivalence_functor]
  exact generalPathToChangeNerveNaturality (rawEvaluation U.unop.theoryIndex D)
    (rawEvaluation V.unop.theoryIndex D) (totalTransport D f)
    (pathRawGroupoidMap D f) (pathEdgeEvaluation D f) n

/-- The original semantic nerve unit from the strict diagram. -/
def contextNerveUnit (U : (NamedContext S K)ᵒᵖ) (n : ℕ) :
    ((nerveRows D n).map (𝟙 U)).toFunctor ≅ 𝟭 (Nerve U.unop.theoryIndex D n) :=
  eqToIso (congrArg Cat.Hom.toFunctor ((nerveRows D n).map_id U))

/-- The original semantic nerve compositor from the strict diagram. -/
def contextNerveComposition (f : U ⟶ V) (g : V ⟶ W) (n : ℕ) :
    ((nerveRows D n).map f).toFunctor ⋙ ((nerveRows D n).map g).toFunctor ≅
      ((nerveRows D n).map (f ≫ g)).toFunctor :=
  eqToIso (congrArg Cat.Hom.toFunctor ((nerveRows D n).map_comp f g).symm)

/-- The actual raw context unit on every original path and comparison. -/
def contextPathsUnit (U : (NamedContext S K)ᵒᵖ) (n : ℕ) :
    contextPathTransport D (𝟙 U) n ≅ 𝟭 (RawPaths U.unop.theoryIndex D n) :=
  EvaluatedTransport.lift (contextPathEvaluationFull D U n)
    (contextPathNaturality D (𝟙 U) n) (EvaluatedTransport.unit (contextPathEvaluation D U n))
    (contextNerveUnit D U n)

/-- The evaluated raw context unit pastes with its original evaluation. -/
theorem contextPathsUnit_paste (U : (NamedContext S K)ᵒᵖ) (n : ℕ) :
    Functor.isoWhiskerRight (contextPathsUnit D U n) (contextPathEvaluation D U n) ≪≫
        EvaluatedTransport.unit (contextPathEvaluation D U n) =
      contextPathNaturality D (𝟙 U) n ≪≫
        Functor.isoWhiskerLeft (contextPathEvaluation D U n) (contextNerveUnit D U n) :=
  EvaluatedTransport.lift_paste (contextPathEvaluationFull D U n) _ _ _

/-- Two actual raw context restrictions compare with the direct restriction on all paths. -/
def contextPathsComposition (f : U ⟶ V) (g : V ⟶ W) (n : ℕ) :
    contextPathTransport D f n ⋙ contextPathTransport D g n ≅ contextPathTransport D (f ≫ g) n :=
  EvaluatedTransport.lift (contextPathEvaluationFull D W n)
    (EvaluatedTransport.paste (contextPathNaturality D f n) (contextPathNaturality D g n))
    (contextPathNaturality D (f ≫ g) n) (contextNerveComposition D f g n)

/-- The raw context compositor's evaluation pastes the two original evaluation squares. -/
theorem contextPathsComposition_paste (f : U ⟶ V) (g : V ⟶ W) (n : ℕ) :
    Functor.isoWhiskerRight (contextPathsComposition D f g n) (contextPathEvaluation D W n) ≪≫
        contextPathNaturality D (f ≫ g) n =
      EvaluatedTransport.paste (contextPathNaturality D f n) (contextPathNaturality D g n) ≪≫
        Functor.isoWhiskerLeft (contextPathEvaluation D U n) (contextNerveComposition D f g n) :=
  EvaluatedTransport.lift_paste (contextPathEvaluationFull D W n) _ _ _

end SHIGURE.SemanticChanges.NativeSetFixedTheory.NamedContext
