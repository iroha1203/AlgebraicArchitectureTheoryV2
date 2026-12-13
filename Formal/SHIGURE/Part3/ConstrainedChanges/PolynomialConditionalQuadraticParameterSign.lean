import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # The parameter sign on the original full quadratic model -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Change the original parameter sign while fixing the state and value carriers. -/
def quadraticParameterSignFrame (s : signature.SortType) :
    globalModel.str.carrier s ≅ globalModel.str.carrier s :=
  match s with
  | .state => Iso.refl _
  | .parameter => negativeIdentityIso _
  | .value => Iso.refl _

/-- Identity on the state line commutes with squaring after any pullback, allowing the parameter
sign in the Construction 8.8 example. -/
private theorem quadraticStateIdentity (Y : Scheme) (g : Y ⟶ base) (x : ModulePoint line g) :
    square.app Y g x ≫ (Scheme.Modules.pullback g).map (𝟙 line) =
      square.app Y g (x ≫ (Scheme.Modules.pullback g).map (𝟙 line)) := by
  rw [CategoryTheory.Functor.map_id]
  exact (Category.comp_id (square.app Y g x)).trans
    (congrArg (square.app Y g) (Category.comp_id x)).symm

/-- The parameter sign preserves the quadratic dynamics and both original constants. -/
def quadraticParameterSignHom : globalModel ⟶ globalModel where
  onSort s := (quadraticParameterSignFrame s).hom
  total_comm Y g f xs := by
    cases f with
    | mix =>
      change (quadraticStructure.toStructure Y g).total .mix xs ≫
          (Scheme.Modules.pullback g).map (𝟙 line) =
        (quadraticStructure.toStructure Y g).total .mix _
      rw [quadraticStructure_mix, quadraticStructure_mix]
      change square.app Y g (xs.get .here) ≫ (Scheme.Modules.pullback g).map (𝟙 line) =
        square.app Y g (xs.get .here ≫ (Scheme.Modules.pullback g).map (𝟙 line))
      exact quadraticStateIdentity Y g (xs.get .here)
    | zero =>
      change (0 : ModulePoint line g) ≫ (Scheme.Modules.pullback g).map (-𝟙 line) = 0
      exact Limits.zero_comp
    | observe =>
      change (0 : ModulePoint line g) ≫ (Scheme.Modules.pullback g).map (𝟙 line) = 0
      exact Limits.zero_comp
  quantity_comm Y g q xs := by
    cases q
    change (quadraticStructure.toStructure Y g).quantity () xs ≫
        (Scheme.Modules.pullback g).map (𝟙 line) =
      (quadraticStructure.toStructure Y g).quantity () _
    rw [quadraticStructure_quantity, quadraticStructure_quantity]
    change square.app Y g (xs.get .here) ≫ (Scheme.Modules.pullback g).map (𝟙 line) =
      square.app Y g (xs.get .here ≫ (Scheme.Modules.pullback g).map (𝟙 line))
    exact quadraticStateIdentity Y g (xs.get .here)

/-- The sortwise sign maps square to identity, supplying the inverse for the full endpoint
automorphism in Construction 8.8. -/
private theorem quadraticParameterSignHom_involutive :
    quadraticParameterSignHom ≫ quadraticParameterSignHom = 𝟙 globalModel := by
  apply SheafPolynomialHom.ext
  funext s
  change (quadraticParameterSignFrame s).hom ≫ (quadraticParameterSignFrame s).hom = 𝟙 _
  cases s with
  | state => exact (quadraticParameterSignFrame .state).hom_inv_id
  | parameter => exact (quadraticParameterSignFrame .parameter).hom_inv_id
  | value => exact (quadraticParameterSignFrame .value).hom_inv_id

/-- The full model automorphism has the same actual sign as its inverse. -/
def quadraticParameterSignIso : globalModel ≅ globalModel :=
  ⟨quadraticParameterSignHom, quadraticParameterSignHom,
    quadraticParameterSignHom_involutive, quadraticParameterSignHom_involutive⟩

/-- The sign on the original parameter remains minus identity on every actual pullback. -/
theorem quadraticParameterSign_pullback (r : Fin 2) :
    ((sheafPolynomialModelPullback (localCover.f r)).mapIso
      quadraticParameterSignIso).hom.onSort SortName.parameter =
        -𝟙 ((globalModel.pullback (localCover.f r)).str.carrier SortName.parameter) := by
  change (Scheme.Modules.pullback (localCover.f r)).map (-𝟙 line) =
    -𝟙 ((Scheme.Modules.pullback (localCover.f r)).obj line)
  rw [CategoryTheory.Functor.map_neg, CategoryTheory.Functor.map_id]

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
