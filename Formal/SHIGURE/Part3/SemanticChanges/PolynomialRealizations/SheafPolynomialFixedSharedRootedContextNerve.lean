import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNerve
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContext
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientUnit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientTower

/-! # The complete rooted polynomial change nerve -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)
variable {S T W : Over X} (f : T ⟶ S) (g : W ⟶ T)

local notation "fiber[" U "," S "]" => FixedTotal D U (rootedData data S)
local notation "restrict[" S "]" => restrictTotal D (data := rootedData data S) inside
local notation "coefficient[" U "," f "]" => rootedCoefficientTotal data D U f

/-- Actual rooted coefficient change acts on every chain and its complete comparisons. -/
def rootedCoefficientNerve (U : NamedContext D K) (n : ℕ) :
    ChangeNerveGroupoid (fiber[U, S]) n ⥤ ChangeNerveGroupoid (fiber[U, T]) n :=
  changeNerveMap (coefficient[U, f]) n

/-- At a rooted datum, restriction uses the actual supported context diagram in every degree. -/
def rootedContextNerves (S : Over X) (n : ℕ) :=
  fixedContextNerves D (rootedData data S) n

/-- The actual rooted mixed comparison on both orders of complete nerve transport. -/
def rootedCoefficientContextNerve (n : ℕ) :=
  changeNerveMapIso (rootedCoefficientContextIso data D inside f) n

/-- Theorem 7.7 rooted unit. Lift the total unit over a test scheme to each degree so its components
compare all vertices of a fixed chain. -/
def rootedCoefficientNerveUnit (U : NamedContext D K) (S : Over X) (n : ℕ) :=
  changeNerveMapIso (rootedCoefficientTotalUnit data D U S) n

/-- The actual rooted coefficient tower on the complete nerve. -/
def rootedCoefficientNerveTower (U : NamedContext D K) (n : ℕ) :=
  changeNerveMapIso (rootedCoefficientTotalTower data D U f g) n

/-- Every simplex operator commutes with rooted coefficients at every supported context. -/
theorem rootedCoefficientNerve_simplex (U : NamedContext D K)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    rootedCoefficientNerve data D f U n.len ⋙ changeNerveSimplexMap (fiber[U, T]) θ =
      changeNerveSimplexMap (fiber[U, S]) θ ⋙ rootedCoefficientNerve data D f U m.len :=
  changeNerveMap_simplex (coefficient[U, f]) θ

/-- Every simplex operator commutes with the actual mixed comparison after
either order of transport of a complete comparison. -/
theorem rootedCoefficientContextNerve_simplex {m n : SimplexCategory} (θ : m ⟶ n) :
    type_of% (changeNerveMapIso_simplex (rootedCoefficientContextIso data D inside f) θ) :=
  changeNerveMapIso_simplex (rootedCoefficientContextIso data D inside f) θ

/-- Every simplex operator preserves the actual rooted coefficient unit. -/
theorem rootedCoefficientNerveUnit_simplex (U : NamedContext D K) (S : Over X)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    type_of% (changeNerveMapIso_simplex (rootedCoefficientTotalUnit data D U S) θ) :=
  changeNerveMapIso_simplex (rootedCoefficientTotalUnit data D U S) θ

/-- Every simplex operator preserves the actual rooted coefficient tower. -/
theorem rootedCoefficientNerveTower_simplex (U : NamedContext D K)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    type_of% (changeNerveMapIso_simplex (rootedCoefficientTotalTower data D U f g) θ) :=
  changeNerveMapIso_simplex (rootedCoefficientTotalTower data D U f g) θ

end SHIGURE.PolynomialRealizations.FixedShared
