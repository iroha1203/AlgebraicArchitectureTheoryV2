import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedContextCells
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedPathCoherence

/-! # Coherent native coefficient and declaration change on every original Copying path -/

universe u j h
noncomputable section
namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V W : D.ClosedContextFamily} {R S T : Scheme.{u}ᵒᵖ}

/-- Evaluate raw paths with the prescribed sheaf datum in the fixed nerve to compare the transport
coherence maps of Theorem 7.7. -/
private abbrev pathEval (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :=
  (fixedRawPathsEquivalence D names data n).functor

/-- The actual coefficient map on all original fixed paths. -/
abbrev fixedCoefficientPaths (names : SharedNames D U K) (b : R ⟶ S)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    (same : Copying.restrictStructure b.unop A = B) (n : ℕ) :
    FixedRawPaths D names A n ⥤ FixedRawPaths D names B n :=
  fixedPathsAlong D (fixedCoefficientBetween D names b same) n

/-- The actual supported context map on all original fixed paths. -/
abbrev fixedContextPaths {small : SharedNames D U K} {large : SharedNames D V K}
    (context : FixedContextSupport D small large)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :
    FixedRawPaths D large data n ⥤ FixedRawPaths D small data n :=
  fixedPathsAlong D (FixedContextSupport.functor D context data) n

/-- The actual coefficient unit is recovered on every original raw path. -/
def fixedCoefficientPathsUnit (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :
    fixedCoefficientPaths D names (𝟙 R) (fixedCoefficientData_id data) n ≅
      𝟭 (FixedRawPaths D names data n) :=
  fixedPathsAlongUnit D (fixedCoefficientUnit D names data) n

/-- The actual direct and pasted scalar transports compare on every original path. -/
def fixedCoefficientPathsComposition (names : SharedNames D U K) (b : R ⟶ S) (c : S ⟶ T)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    {C : SheafStructure K (Scheme.zariskiTopology.over T.unop)}
    (h : Copying.restrictStructure b.unop A = B) (k : Copying.restrictStructure c.unop B = C) (n : ℕ) :
    fixedCoefficientPaths D names b h n ⋙ fixedCoefficientPaths D names c k n ≅
      fixedCoefficientPaths D names (b ≫ c) (fixedCoefficientData_comp b c h k) n :=
  fixedPathsAlongComposition D (fixedCoefficientComposition D names b c h k) n

/-- The actual context unit is recovered on every original raw path. -/
def fixedContextPathsUnit (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :
    fixedContextPaths D (FixedContextSupport.id D names) data n ≅ 𝟭 (FixedRawPaths D names data n) :=
  fixedPathsAlongUnit D (fixedContextUnit D names data) n

/-- The actual direct and pasted context restrictions compare on every original path. -/
def fixedContextPathsComposition
    {small : SharedNames D U K} {middle : SharedNames D V K} {large : SharedNames D W K}
    (first : FixedContextSupport D middle large) (second : FixedContextSupport D small middle)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :
    fixedContextPaths D first data n ⋙ fixedContextPaths D second data n ≅
      fixedContextPaths D (FixedContextSupport.comp D first second) data n :=
  fixedPathsAlongComposition D (fixedContextComposition D first second data) n

/-- The original native coefficient/context cell compares the two raw paths, with their same prescribed structure. -/
def fixedCoefficientContextPaths {small : SharedNames D U K} {large : SharedNames D V K}
    (context : FixedContextSupport D small large) (b : R ⟶ S)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    (same : Copying.restrictStructure b.unop A = B) (n : ℕ) :
    fixedContextPaths D context A n ⋙ fixedCoefficientPaths D small b same n ≅
      fixedCoefficientPaths D large b same n ⋙ fixedContextPaths D context B n :=
  fixedPathsAlongInterchange D (fixedCoefficientContext D context b same) n

/-- The original scalar unit satisfies the complete evaluation pasting equation. -/
theorem fixedCoefficientPathsUnit_paste (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :
    Functor.isoWhiskerRight (fixedCoefficientPathsUnit D names data n) (pathEval D names data n) ≪≫
        EvaluatedTransport.unit (pathEval D names data n) =
      fixedPathsAlong_evaluation D (fixedCoefficientBetween D names (𝟙 R) (fixedCoefficientData_id data)) n ≪≫
        Functor.isoWhiskerLeft (pathEval D names data n)
          (fixedNerveAlongUnit D (fixedCoefficientUnit D names data) n) :=
  fixedPathsAlongUnit_paste D (fixedCoefficientUnit D names data) n

/-- The two original scalar evaluation squares paste to the direct composite evaluation. -/
theorem fixedCoefficientPathsComposition_paste (names : SharedNames D U K) (b : R ⟶ S) (c : S ⟶ T)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    {C : SheafStructure K (Scheme.zariskiTopology.over T.unop)}
    (h : Copying.restrictStructure b.unop A = B) (k : Copying.restrictStructure c.unop B = C) (n : ℕ) :
    Functor.isoWhiskerRight (fixedCoefficientPathsComposition D names b c h k n) (pathEval D names C n) ≪≫
        fixedPathsAlong_evaluation D (fixedCoefficientBetween D names (b ≫ c) (fixedCoefficientData_comp b c h k)) n =
      EvaluatedTransport.paste (fixedPathsAlong_evaluation D (fixedCoefficientBetween D names b h) n)
        (fixedPathsAlong_evaluation D (fixedCoefficientBetween D names c k) n) ≪≫
        Functor.isoWhiskerLeft (pathEval D names A n)
          (fixedNerveAlongComposition D (fixedCoefficientComposition D names b c h k) n) :=
  fixedPathsAlongComposition_paste D (fixedCoefficientComposition D names b c h k) n

/-- The original context unit satisfies the same evaluation pasting equation. -/
theorem fixedContextPathsUnit_paste (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :
    Functor.isoWhiskerRight (fixedContextPathsUnit D names data n) (pathEval D names data n) ≪≫
        EvaluatedTransport.unit (pathEval D names data n) =
      fixedPathsAlong_evaluation D (FixedContextSupport.functor D (FixedContextSupport.id D names) data) n ≪≫
        Functor.isoWhiskerLeft (pathEval D names data n)
          (fixedNerveAlongUnit D (fixedContextUnit D names data) n) :=
  fixedPathsAlongUnit_paste D (fixedContextUnit D names data) n

/-- The original two context evaluation squares paste to the direct restriction evaluation. -/
theorem fixedContextPathsComposition_paste
    {small : SharedNames D U K} {middle : SharedNames D V K} {large : SharedNames D W K}
    (first : FixedContextSupport D middle large) (second : FixedContextSupport D small middle)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :
    Functor.isoWhiskerRight (fixedContextPathsComposition D first second data n) (pathEval D small data n) ≪≫
        fixedPathsAlong_evaluation D (FixedContextSupport.functor D (FixedContextSupport.comp D first second) data) n =
      EvaluatedTransport.paste (fixedPathsAlong_evaluation D (FixedContextSupport.functor D first data) n)
        (fixedPathsAlong_evaluation D (FixedContextSupport.functor D second data) n) ≪≫
        Functor.isoWhiskerLeft (pathEval D large data n)
          (fixedNerveAlongComposition D (fixedContextComposition D first second data) n) :=
  fixedPathsAlongComposition_paste D (fixedContextComposition D first second data) n

/-- The two original coefficient/context evaluations paste through the same actual native interchange. -/
theorem fixedCoefficientContextPaths_paste {small : SharedNames D U K} {large : SharedNames D V K}
    (context : FixedContextSupport D small large) (b : R ⟶ S)
    {A : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {B : SheafStructure K (Scheme.zariskiTopology.over S.unop)}
    (same : Copying.restrictStructure b.unop A = B) (n : ℕ) :
    Functor.isoWhiskerRight (fixedCoefficientContextPaths D context b same n) (pathEval D small B n) ≪≫
        EvaluatedTransport.paste (fixedPathsAlong_evaluation D (fixedCoefficientBetween D large b same) n)
          (fixedPathsAlong_evaluation D (FixedContextSupport.functor D context B) n) =
      EvaluatedTransport.paste (fixedPathsAlong_evaluation D (FixedContextSupport.functor D context A) n)
        (fixedPathsAlong_evaluation D (fixedCoefficientBetween D small b same) n) ≪≫
        Functor.isoWhiskerLeft (pathEval D large A n)
          (fixedNerveAlongInterchange D (fixedCoefficientContext D context b same) n) :=
  fixedPathsAlongInterchange_paste D (fixedCoefficientContext D context b same) n

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
