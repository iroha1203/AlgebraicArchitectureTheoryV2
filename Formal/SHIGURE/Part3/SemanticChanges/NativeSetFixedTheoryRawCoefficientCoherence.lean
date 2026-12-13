import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryNerveTransport

/-! # Coefficient coherence on the original fixed Set paths -/

universe u j h b bh

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory
open CategoryTheory Opposite SetTheory

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (I : J ⥤ ClosedFixedTheory K) (D : Structure K)
  (B : Type b) [Category.{bh} B]

/-- Evaluate raw paths at the given theory diagram and fixed structure to compare nominal Set
coefficient actions in Theorem 7.7. -/
private abbrev pathEvaluation (n : ℕ) := (rawPathsEquivalence I D n).functor

/-- Obtain full faithfulness from the path equivalence to lift the nominal coefficient unit and
compositor in Theorem 7.7. -/
private def pathEvaluationFull (n : ℕ) : (pathEvaluation I D n).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (pathEvaluation I D n)

/-- The actual nominal Set coefficient composition is the composite of its original identity comparisons. -/
def coefficientNerveComposition {Q Q' Q'' : B} (v : Q ⟶ Q') (w : Q' ⟶ Q'') (n : ℕ) :
    coefficientNerve I D B v n ⋙ coefficientNerve I D B w n ≅ coefficientNerve I D B (v ≫ w) n :=
  Functor.isoWhiskerRight (coefficientNerveId I D B v n) (coefficientNerve I D B w n) ≪≫
    Functor.leftUnitor _ ≪≫ coefficientNerveId I D B w n ≪≫
    (coefficientNerveId I D B (v ≫ w) n).symm

/-- The actual nominal unit fixes every original witnessed path and comparison. -/
def coefficientPathsUnit (Q : B) (n : ℕ) :
    coefficientPaths I D B (𝟙 Q) n ≅ 𝟭 (RawPaths I D n) :=
  EvaluatedTransport.lift (pathEvaluationFull I D n)
    (coefficientNerve_naturality I D B (𝟙 Q) n)
    (EvaluatedTransport.unit (pathEvaluation I D n)) (coefficientNerveId I D B (𝟙 Q) n)

/-- Evaluation of the raw unit pastes with the existing coefficient evaluation square. -/
theorem coefficientPathsUnit_paste (Q : B) (n : ℕ) :
    Functor.isoWhiskerRight (coefficientPathsUnit I D B Q n) (pathEvaluation I D n) ≪≫
        EvaluatedTransport.unit (pathEvaluation I D n) =
      coefficientNerve_naturality I D B (𝟙 Q) n ≪≫
        Functor.isoWhiskerLeft (pathEvaluation I D n) (coefficientNerveId I D B (𝟙 Q) n) :=
  EvaluatedTransport.lift_paste (pathEvaluationFull I D n) _ _ _

/-- Successive actual nominal coefficient actions compare with the direct composite on all raw paths. -/
def coefficientPathsComposition {Q Q' Q'' : B} (v : Q ⟶ Q') (w : Q' ⟶ Q'') (n : ℕ) :
    coefficientPaths I D B v n ⋙ coefficientPaths I D B w n ≅ coefficientPaths I D B (v ≫ w) n :=
  EvaluatedTransport.lift (pathEvaluationFull I D n)
    (EvaluatedTransport.paste (coefficientNerve_naturality I D B v n)
      (coefficientNerve_naturality I D B w n))
    (coefficientNerve_naturality I D B (v ≫ w) n) (coefficientNerveComposition I D B v w n)

/-- The raw compositor's evaluation pastes the two existing coefficient squares in order. -/
theorem coefficientPathsComposition_paste {Q Q' Q'' : B} (v : Q ⟶ Q') (w : Q' ⟶ Q'') (n : ℕ) :
    Functor.isoWhiskerRight (coefficientPathsComposition I D B v w n) (pathEvaluation I D n) ≪≫
        coefficientNerve_naturality I D B (v ≫ w) n =
      EvaluatedTransport.paste (coefficientNerve_naturality I D B v n)
        (coefficientNerve_naturality I D B w n) ≪≫
        Functor.isoWhiskerLeft (pathEvaluation I D n) (coefficientNerveComposition I D B v w n) :=
  EvaluatedTransport.lift_paste (pathEvaluationFull I D n) _ _ _

namespace NamedContext

variable {S : ChosenInterpretations.{u} J} {U V : (NamedContext S K)ᵒᵖ}
  (f : U ⟶ V)

/-- Apply the nerve diagram to the given opposite context arrow for the semantic side of the mixed
square in Theorem 7.7. -/
private abbrev nerveTransport (n : ℕ) :=
  ((nerveRows D n).map f).toFunctor

/-- Specialize full faithfulness to a named context's theory index to lift the mixed comparison of
Theorem 7.7. -/
private def namedEvaluationFull (X : (NamedContext S K)ᵒᵖ) (n : ℕ) :
    (contextPathEvaluation D X n).FullyFaithful :=
  pathEvaluationFull X.unop.theoryIndex D n

/-- Use the nominal coefficient evaluation square at a chosen named context as a factor in both
pastes of Theorem 7.7. -/
private abbrev namedCoefficientNaturality (X : (NamedContext S K)ᵒᵖ)
    {Q Q' : B} (v : Q ⟶ Q') (n : ℕ) :
    coefficientPaths X.unop.theoryIndex D B v n ⋙ contextPathEvaluation D X n ≅
      contextPathEvaluation D X n ⋙ coefficientNerve X.unop.theoryIndex D B v n :=
  coefficientNerve_naturality X.unop.theoryIndex D B v n

/-- The original nominal Set coefficient maps commute with named context transport,
using the coefficient comparisons furnished by the actual constant family. -/
def coefficientContextNerve {Q Q' : B} (v : Q ⟶ Q') (n : ℕ) :
    coefficientNerve U.unop.theoryIndex D B v n ⋙ nerveTransport D f n ≅
      nerveTransport D f n ⋙ coefficientNerve V.unop.theoryIndex D B v n :=
  Functor.isoWhiskerRight (coefficientNerveId U.unop.theoryIndex D B v n) (nerveTransport D f n) ≪≫
    Functor.leftUnitor (nerveTransport D f n) ≪≫
    (Functor.rightUnitor (nerveTransport D f n)).symm ≪≫
    (Functor.isoWhiskerLeft (nerveTransport D f n) (coefficientNerveId V.unop.theoryIndex D B v n)).symm

/-- Paste the coefficient square at the source with the given named restriction to evaluate the
first route in Theorem 7.7. -/
private def coefficientThenContext {Q Q' : B} (v : Q ⟶ Q') (n : ℕ) :=
  EvaluatedTransport.paste
    (E₀ := contextPathEvaluation D U n) (E₁ := contextPathEvaluation D U n)
    (E₂ := contextPathEvaluation D V n)
    (L := coefficientPaths U.unop.theoryIndex D B v n) (R := contextPathTransport D f n)
    (M := coefficientNerve U.unop.theoryIndex D B v n) (N := nerveTransport D f n)
    (namedCoefficientNaturality D B U v n) (contextPathNaturality D f n)

/-- Paste named restriction with the coefficient square at the target to evaluate the opposite route
in Theorem 7.7. -/
private def contextThenCoefficient {Q Q' : B} (v : Q ⟶ Q') (n : ℕ) :=
  EvaluatedTransport.paste
    (E₀ := contextPathEvaluation D U n) (E₁ := contextPathEvaluation D V n)
    (E₂ := contextPathEvaluation D V n)
    (L := contextPathTransport D f n) (R := coefficientPaths V.unop.theoryIndex D B v n)
    (M := nerveTransport D f n) (N := coefficientNerve V.unop.theoryIndex D B v n)
    (contextPathNaturality D f n) (namedCoefficientNaturality D B V v n)

/-- The two actual transports commute on every original witnessed path and comparison. -/
def coefficientContextPaths {Q Q' : B} (v : Q ⟶ Q') (n : ℕ) :
    coefficientPaths U.unop.theoryIndex D B v n ⋙ contextPathTransport D f n ≅
      contextPathTransport D f n ⋙ coefficientPaths V.unop.theoryIndex D B v n :=
  EvaluatedTransport.lift (namedEvaluationFull D V n)
    (coefficientThenContext D B f v n) (contextThenCoefficient D B f v n)
    (coefficientContextNerve D B f v n)

/-- Evaluation of the mixed comparison pastes the original context and coefficient squares. -/
theorem coefficientContextPaths_paste {Q Q' : B} (v : Q ⟶ Q') (n : ℕ) :
    Functor.isoWhiskerRight (coefficientContextPaths D B f v n) (contextPathEvaluation D V n) ≪≫
        contextThenCoefficient D B f v n =
      coefficientThenContext D B f v n ≪≫
        Functor.isoWhiskerLeft (contextPathEvaluation D U n) (coefficientContextNerve D B f v n) :=
  EvaluatedTransport.lift_paste (namedEvaluationFull D V n)
    (coefficientThenContext D B f v n) (contextThenCoefficient D B f v n)
    (coefficientContextNerve D B f v n)

end NamedContext
end SHIGURE.SemanticChanges.NativeSetFixedTheory
