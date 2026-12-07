import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryNerveTransport

/-! # Segal transport on the original fixed Set paths -/

universe u j h b bh

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory
open CategoryTheory Opposite SetTheory

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (I : J ⥤ ClosedFixedTheory K) (D : Structure K)
  (B : Type b) [Category.{bh} B]

/-- Read the original raw paths as the actual two-factor Segal groupoid with its gluing isomorphism. -/
def rawPathSegal (n : ℕ) :
    RawPaths I D (n + 2) ≌ ChangeNervePair (TotalCategory (semantics I D)) n :=
  evaluatedPathSegal n (rawPathsEquivalence I D (n + 2))

/-- Coefficient transport commutes with the actual raw Segal evaluation and its gluing. -/
def coefficientPathsSegal {Q Q' : B} (v : Q ⟶ Q') (n : ℕ) :
    coefficientPaths I D B v (n + 2) ⋙ (rawPathSegal I D n).functor ≅
      (rawPathSegal I D n).functor ⋙ changeNervePairMap (coefficientTotal I D B v) n :=
  evaluatedPathSegalNaturality n (coefficientTotal I D B v)
    (rawPathsEquivalence I D (n + 2)) (rawPathsEquivalence I D (n + 2))
    (coefficientPaths I D B v (n + 2)) (coefficientNerve_naturality I D B v (n + 2))

/-- Coefficient transport commutes with recovery of raw paths from the actual Segal factors. -/
def coefficientPathsSegalInverse {Q Q' : B} (v : Q ⟶ Q') (n : ℕ) :
    (rawPathSegal I D n).inverse ⋙ coefficientPaths I D B v (n + 2) ≅
      changeNervePairMap (coefficientTotal I D B v) n ⋙ (rawPathSegal I D n).inverse :=
  evaluatedPathSegalInverseNaturality n (coefficientTotal I D B v)
    (rawPathsEquivalence I D (n + 2)) (rawPathsEquivalence I D (n + 2))
    (coefficientPaths I D B v (n + 2)) (coefficientNerve_naturality I D B v (n + 2))

namespace NamedContext

variable {S : ChosenInterpretations.{u} J} {U V : (NamedContext S K)ᵒᵖ}
  (f : U ⟶ V)

/-- Actual context restriction commutes with raw Segal evaluation and transports the specified gluing. -/
def contextPathsSegal (n : ℕ) :
    contextPathTransport D f (n + 2) ⋙ (rawPathSegal V.unop.theoryIndex D n).functor ≅
      (rawPathSegal U.unop.theoryIndex D n).functor ⋙ changeNervePairMap (totalTransport D f) n :=
  evaluatedPathSegalNaturality n (totalTransport D f)
    (rawPathsEquivalence U.unop.theoryIndex D (n + 2))
    (rawPathsEquivalence V.unop.theoryIndex D (n + 2))
    (contextPathTransport D f (n + 2)) (contextPathNaturality D f (n + 2))

/-- Actual context restriction commutes with recovery of raw paths using the same evaluation. -/
def contextPathsSegalInverse (n : ℕ) :
    (rawPathSegal U.unop.theoryIndex D n).inverse ⋙ contextPathTransport D f (n + 2) ≅
      changeNervePairMap (totalTransport D f) n ⋙ (rawPathSegal V.unop.theoryIndex D n).inverse :=
  inverseEvaluationNaturality (rawPathSegal U.unop.theoryIndex D n)
    (rawPathSegal V.unop.theoryIndex D n) (contextPathsSegal D f n)

end NamedContext
end SHIGURE.SemanticChanges.NativeSetFixedTheory
