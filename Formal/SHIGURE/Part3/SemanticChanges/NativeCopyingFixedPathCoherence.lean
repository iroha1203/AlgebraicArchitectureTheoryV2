import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedRawPathTransport
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Lift native fixed transport cells through all original Copying paths -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V W V' : D.ClosedContextFamily} {R S T S' : Scheme.{u}ᵒᵖ}
  {names₀ : SharedNames D U K} {names₁ : SharedNames D V K} {names₂ : SharedNames D W K}
  {names₁' : SharedNames D V' K}
  {data₀ : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
  {data₁ : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
  {data₂ : SheafStructure K (Scheme.zariskiTopology.over T.unop)}
  {data₁' : SheafStructure K (Scheme.zariskiTopology.over S'.unop)}

/-- Reconstruct the fixed nerve from paths of the given length and shared datum to check transport
coherence in Theorem 7.7. -/
private abbrev eval (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :=
  (fixedRawPathsEquivalence D names data n).functor

/-- Extract full faithfulness from the path equivalence so native transport comparisons lift
uniquely in Theorem 7.7. -/
private def evalFullyFaithful (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :
    (eval D names data n).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (eval D names data n)

/-- The actual native identity comparison in every nerve degree. -/
def fixedNerveAlongUnit {L : FixedTotal D names₀ data₀ ⥤ FixedTotal D names₀ data₀}
    (unit : L ≅ 𝟭 _) (n : ℕ) :
    changeNerveMap L n ≅ 𝟭 (FixedNerve D names₀ data₀ n) :=
  changeNerveMapIso unit n ≪≫ changeNerveMapId _ n

/-- The native identity comparison lifts to every original raw path. -/
def fixedPathsAlongUnit {L : FixedTotal D names₀ data₀ ⥤ FixedTotal D names₀ data₀}
    (unit : L ≅ 𝟭 _) (n : ℕ) :
    fixedPathsAlong D L n ≅ 𝟭 (FixedRawPaths D names₀ data₀ n) :=
  EvaluatedTransport.lift (evalFullyFaithful D names₀ data₀ n)
    (fixedPathsAlong_evaluation D L n) (EvaluatedTransport.unit (eval D names₀ data₀ n))
    (fixedNerveAlongUnit D unit n)

/-- The raw unit evaluates to the original native unit through its given evaluation square. -/
theorem fixedPathsAlongUnit_paste {L : FixedTotal D names₀ data₀ ⥤ FixedTotal D names₀ data₀}
    (unit : L ≅ 𝟭 _) (n : ℕ) :
    Functor.isoWhiskerRight (fixedPathsAlongUnit D unit n) (eval D names₀ data₀ n) ≪≫
        EvaluatedTransport.unit (eval D names₀ data₀ n) =
      fixedPathsAlong_evaluation D L n ≪≫
        Functor.isoWhiskerLeft (eval D names₀ data₀ n) (fixedNerveAlongUnit D unit n) :=
  EvaluatedTransport.lift_paste (evalFullyFaithful D names₀ data₀ n) _ _ _

variable {L : FixedTotal D names₀ data₀ ⥤ FixedTotal D names₁ data₁}
  {M : FixedTotal D names₁ data₁ ⥤ FixedTotal D names₂ data₂}

/-- The actual direct native route is compared with the pasted route on the nerve. -/
def fixedNerveAlongComposition {N : FixedTotal D names₀ data₀ ⥤ FixedTotal D names₂ data₂}
    (composition : L ⋙ M ≅ N) (n : ℕ) :
    changeNerveMap L n ⋙ changeNerveMap M n ≅ changeNerveMap N n :=
  (changeNerveMapComp L M n).symm ≪≫ changeNerveMapIso composition n

/-- The actual compositor lifts on every original raw path. -/
def fixedPathsAlongComposition {N : FixedTotal D names₀ data₀ ⥤ FixedTotal D names₂ data₂}
    (composition : L ⋙ M ≅ N) (n : ℕ) :
    fixedPathsAlong D L n ⋙ fixedPathsAlong D M n ≅ fixedPathsAlong D N n :=
  EvaluatedTransport.lift (evalFullyFaithful D names₂ data₂ n)
    (EvaluatedTransport.paste (fixedPathsAlong_evaluation D L n) (fixedPathsAlong_evaluation D M n))
    (fixedPathsAlong_evaluation D N n) (fixedNerveAlongComposition D composition n)

/-- Direct raw evaluation after the compositor agrees with the pasted
evaluation and the original native compositor. -/
theorem fixedPathsAlongComposition_paste
    {N : FixedTotal D names₀ data₀ ⥤ FixedTotal D names₂ data₂}
    (composition : L ⋙ M ≅ N) (n : ℕ) :
    Functor.isoWhiskerRight (fixedPathsAlongComposition D composition n) (eval D names₂ data₂ n) ≪≫
        fixedPathsAlong_evaluation D N n =
      EvaluatedTransport.paste (fixedPathsAlong_evaluation D L n) (fixedPathsAlong_evaluation D M n) ≪≫
        Functor.isoWhiskerLeft (eval D names₀ data₀ n) (fixedNerveAlongComposition D composition n) :=
  EvaluatedTransport.lift_paste (evalFullyFaithful D names₂ data₂ n) _ _ _

variable {L' : FixedTotal D names₀ data₀ ⥤ FixedTotal D names₁' data₁'}
  {M' : FixedTotal D names₁' data₁' ⥤ FixedTotal D names₂ data₂}

/-- The original native mixed cell acts on every actual fixed simplex. -/
def fixedNerveAlongInterchange (mixed : L ⋙ M ≅ L' ⋙ M') (n : ℕ) :
    changeNerveMap L n ⋙ changeNerveMap M n ≅ changeNerveMap L' n ⋙ changeNerveMap M' n :=
  (changeNerveMapComp L M n).symm ≪≫ changeNerveMapIso mixed n ≪≫ changeNerveMapComp L' M' n

/-- The same native mixed cell compares the two original raw paths. -/
def fixedPathsAlongInterchange (mixed : L ⋙ M ≅ L' ⋙ M') (n : ℕ) :
    fixedPathsAlong D L n ⋙ fixedPathsAlong D M n ≅ fixedPathsAlong D L' n ⋙ fixedPathsAlong D M' n :=
  EvaluatedTransport.lift (evalFullyFaithful D names₂ data₂ n)
    (EvaluatedTransport.paste (fixedPathsAlong_evaluation D L n) (fixedPathsAlong_evaluation D M n))
    (EvaluatedTransport.paste (fixedPathsAlong_evaluation D L' n) (fixedPathsAlong_evaluation D M' n))
    (fixedNerveAlongInterchange D mixed n)

/-- The two original pasted evaluation routes are identified by the same
native mixed cell, in every degree and on every full path comparison. -/
theorem fixedPathsAlongInterchange_paste (mixed : L ⋙ M ≅ L' ⋙ M') (n : ℕ) :
    Functor.isoWhiskerRight (fixedPathsAlongInterchange D mixed n) (eval D names₂ data₂ n) ≪≫
        EvaluatedTransport.paste (fixedPathsAlong_evaluation D L' n)
          (fixedPathsAlong_evaluation D M' n) =
      EvaluatedTransport.paste (fixedPathsAlong_evaluation D L n) (fixedPathsAlong_evaluation D M n) ≪≫
        Functor.isoWhiskerLeft (eval D names₀ data₀ n) (fixedNerveAlongInterchange D mixed n) :=
  EvaluatedTransport.lift_paste (evalFullyFaithful D names₂ data₂ n) _ _ _

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
