import Formal.SHIGURE.Part3.SemanticChanges.ChangeNervePathsTransport
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSegalTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextDiagram

/-! # The original fixed polynomial change nerve under coefficients and supported contexts -/

universe u j h c v

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open NativeSetFixedTheory

/-- Take the original complete chain groupoid functor at one degree. -/
private def nerveLevel (n : ℕ) : Cat.{v,c} ⥤ Cat.{v,max c v} where
  obj C := Cat.of (ChangeNerveGroupoid C n)
  map f := (changeNerveMap f.toFunctor n).toCatHom
  map_id C := Cat.ext (show changeNerveMap (𝟭 C) n = 𝟭 _ from rfl)
  map_comp f g := Cat.ext (show changeNerveMap (f.toFunctor ⋙ g.toFunctor) n =
    changeNerveMap f.toFunctor n ⋙ changeNerveMap g.toFunctor n from rfl)

/-- The original simplex maps act naturally on complete chains and comparisons. -/
private def nerveLevelSimplex {m n : SimplexCategory} (θ : m ⟶ n) :
    (nerveLevel n.len : Cat.{v,c} ⥤ Cat.{v,max c v}) ⟶ nerveLevel m.len where
  app C := (changeNerveSimplexMap C θ).toCatHom
  naturality {_ _} f := Cat.ext (changeNerveMap_simplex f.toFunctor θ)

/-- The whole nerve action of a diagram transformation commutes with each simplex map. -/
def nerveDiagramSimplexLaw {I : Type*} [Category* I] {A B : I ⥤ Cat.{v,c}}
    (comparison : A ⟶ B) {m n : SimplexCategory} (θ : m ⟶ n) : Prop :=
    Functor.whiskerRight comparison (nerveLevel n.len) ≫ Functor.whiskerLeft B (nerveLevelSimplex θ) =
      Functor.whiskerLeft A (nerveLevelSimplex θ) ≫ Functor.whiskerRight comparison (nerveLevel m.len)

private theorem nerveDiagramSimplexLaw_holds {I : Type*} [Category* I] {A B : I ⥤ Cat.{v,c}}
    (comparison : A ⟶ B) {m n : SimplexCategory} (θ : m ⟶ n) :
    nerveDiagramSimplexLaw comparison θ := by
  apply NatTrans.ext
  funext i
  exact (nerveLevelSimplex θ).naturality (comparison.app i)

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X Y : Scheme.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Every supported context acts in every degree of the original fixed polynomial nerve. -/
def fixedContextNerves (data : SharedModels X K) (n : ℕ) :=
  fixedContextTotals D data ⋙ nerveLevel n

/-- Every simplex map is natural on all supported context restrictions. -/
def fixedContextNerveSimplex (data : SharedModels X K) {m n : SimplexCategory} (θ : m ⟶ n) :
    fixedContextNerves D data n.len ⟶ fixedContextNerves D data m.len :=
  Functor.whiskerLeft (fixedContextTotals D data) (nerveLevelSimplex θ)

/-- Original scheme pullback acts on all fixed chains and comparisons, naturally in all supported contexts. -/
def fixedContextNerveCoefficients (f : Y ⟶ X) (data : SharedModels X K) (n : ℕ) :
    fixedContextNerves D data n ⟶ fixedContextNerves D ((SharedModels.pullback f).obj data) n :=
  Functor.whiskerRight (fixedContextCoefficients D f data) (nerveLevel n)

/-- Every face and degeneracy commutes with the actual scheme pullback on the entire context diagram. -/
theorem fixedContextNerveCoefficients_simplex (f : Y ⟶ X) (data : SharedModels X K)
    {m n : SimplexCategory} (θ : m ⟶ n) :
    nerveDiagramSimplexLaw (fixedContextCoefficients D f data) θ :=
  nerveDiagramSimplexLaw_holds (fixedContextCoefficients D f data) θ

/-- The original all-length path equivalence is natural in scheme pullback on the fixed model category. -/
def coefficientNervePathsIso (U : NamedContext D K) (f : Y ⟶ X) (data : SharedModels X K)
    (n : ℕ) :=
  changeNervePathsNaturalityIso (coefficientTotal D U f data) n

/-- The original all-length path equivalence is natural in supported context restriction. -/
def restrictNervePathsIso {U V : NamedContext D K} (inside : U ≤ V) (data : SharedModels X K)
    (n : ℕ) :=
  changeNervePathsNaturalityIso (restrictTotal D (data := data) inside) n

/-- The original Segal step after scheme change keeps the full adjacent change and comparison. -/
def coefficientNerveSegalIso (U : NamedContext D K) (f : Y ⟶ X) (data : SharedModels X K)
    (n : ℕ) :=
  changeNerveSegalStep_naturality (coefficientTotal D U f data) n

/-- The original Segal step after supported restriction keeps the full adjacent change and comparison. -/
def restrictNerveSegalIso {U V : NamedContext D K} (inside : U ≤ V) (data : SharedModels X K)
    (n : ℕ) :=
  changeNerveSegalStep_naturality (restrictTotal D (data := data) inside) n

end SHIGURE.PolynomialRealizations.FixedShared
