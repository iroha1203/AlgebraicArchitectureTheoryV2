import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedRawPathTransport
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Both directions of the fixed Copying path equivalence under native transport -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}
  {small : SharedNames D U K} {large : SharedNames D V K}
  {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
  {newData : SheafStructure K (Scheme.zariskiTopology.over S.unop)}

/-- The original raw paths and actual Segal factors retain the same
intermediate isomorphism. -/
def fixedRawPathSegal (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) (n : ℕ) :
    FixedRawPaths D names data (n + 2) ≌ ChangeNervePair (FixedTotal D names data) n :=
  evaluatedPathSegal n (fixedRawPathsEquivalence D names data (n + 2))

/-- Native transport commutes with the original raw Segal evaluation. -/
def fixedRawPathSegalAlong (L : FixedTotal D small data ⥤ FixedTotal D large newData) (n : ℕ) :
    fixedPathsAlong D L (n + 2) ⋙ (fixedRawPathSegal D large newData n).functor ≅
      (fixedRawPathSegal D small data n).functor ⋙ changeNervePairMap L n :=
  evaluatedPathSegalNaturality n L (fixedRawPathsEquivalence D small data (n + 2))
    (fixedRawPathsEquivalence D large newData (n + 2)) (fixedPathsAlong D L (n + 2))
    (fixedPathsAlong_evaluation D L (n + 2))

/-- Native transport commutes with recovery of the original raw path from
the actual Segal factors and their gluing isomorphism. -/
def fixedRawPathSegalAlongInverse (L : FixedTotal D small data ⥤ FixedTotal D large newData) (n : ℕ) :
    (fixedRawPathSegal D small data n).inverse ⋙ fixedPathsAlong D L (n + 2) ≅
      changeNervePairMap L n ⋙ (fixedRawPathSegal D large newData n).inverse :=
  evaluatedPathSegalInverseNaturality n L (fixedRawPathsEquivalence D small data (n + 2))
    (fixedRawPathsEquivalence D large newData (n + 2)) (fixedPathsAlong D L (n + 2))
    (fixedPathsAlong_evaluation D L (n + 2))

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
