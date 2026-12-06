import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialTheorySemantics
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearMatrixChanges
import Formal.SHIGURE.Part3.SemanticChanges.TheorySemanticsAssembly
import Mathlib.Algebra.Category.Ring.Basic

/-! # Actual coefficient and theory rows for natural polynomial models

Setting 7.1 and Proposition 7.9(4) act on independent all-algebra natural
models and all natural linear primitive-preserving maps. Coefficient change
uses the existing semantic restriction to target-ring algebras. Theory change
uses the original Part I quotient of all typed interpretations.

## Implementation notes

The native functor equalities are proved before assembling the rows. Existing
`TheoryRows.assemble` supplies the unit/composition modifications and their
triangle, pentagon and interchange coherence. No coherence or degree theorem
is supplied as a new model field. Bounded subfamilies use the separately proved
exact generic degree criterion, while these rows allow unrestricted degrees.
-/

universe u
noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory Opposite SemanticChanges

namespace NaturalModels

variable {R S E : Type u} [CommRing R] [CommRing S] [CommRing E]
  (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Every coefficient homomorphism acts on the original model and all its independent linear arrows. -/
def coefficientChange (b : R →+* S) : NaturalModels R T ⥤ NaturalModels S T where
  obj A := ⟨A.1, A.2.baseChange b⟩
  map f := f.baseChange b
  map_id A := by
    apply Subtype.ext
    apply NaturalLinearStateFamily.ext
    intro K inst alg s x
    rfl
  map_comp f g := by
    apply Subtype.ext
    apply NaturalLinearStateFamily.ext
    intro K inst alg s x
    rfl

/-- The original rank family and independently base-changed whole model are retained. -/
@[simp] theorem coefficientChange_obj (b : R →+* S) (A : NaturalModels R T) :
    (coefficientChange T b).obj A = ⟨A.1, A.2.baseChange b⟩ := rfl

/-- Every rectangular state matrix is transported entrywise by the original ring map. -/
theorem coefficientChange_map_matrices (b : R →+* S) {A B : NaturalModels R T} (f : A ⟶ B) :
    ((coefficientChange T b).map f).val.matrices = f.val.matrices.map b :=
  f.val.matrices_semanticBaseChange b

/-- Coefficient change reads the same entire native model on the restricted coefficient algebra. -/
theorem coefficientChange_evaluate (b : R →+* S) (A : NaturalModels R T)
    (K : Type u) [CommRing K] [Algebra S K] :
    letI : Algebra R K := Algebra.compHom K b
    ((coefficientChange T b).obj A).2.evaluate K = A.2.evaluate K := rfl

/-- Identity coefficient change fixes the entire model-category functor, including every natural map. -/
theorem coefficientChange_id : coefficientChange T (RingHom.id R) = 𝟭 (NaturalModels R T) := by
  have objects (A : NaturalModels R T) : (coefficientChange T (RingHom.id R)).obj A = A := by
    rcases A with ⟨rank, A⟩
    change (⟨rank, A.baseChange (RingHom.id R)⟩ : NaturalModels R T) = ⟨rank, A⟩
    exact Sigma.ext rfl (heq_of_eq A.baseChange_id)
  refine CategoryTheory.Functor.ext objects ?_
  intro A B f
  apply hom_ext
  intro K inst alg s x
  simp only [Functor.id_map, comp_apply, eqToHom_apply]
  change (f.val.semanticBaseChange (RingHom.id R)).app K s x = f.val.app K s x
  rw [NaturalLinearStateFamily.semanticBaseChange_id]

/-- Two arbitrary coefficient changes compose on the same independent whole models and maps. -/
theorem coefficientChange_comp (b : R →+* S) (c : S →+* E) :
    coefficientChange T b ⋙ coefficientChange T c = coefficientChange T (c.comp b) := by
  have objects (A : NaturalModels R T) :
      (coefficientChange T b ⋙ coefficientChange T c).obj A =
        (coefficientChange T (c.comp b)).obj A := by
    rcases A with ⟨rank, A⟩
    change (⟨rank, (A.baseChange b).baseChange c⟩ : NaturalModels E T) =
      ⟨rank, A.baseChange (c.comp b)⟩
    exact Sigma.ext rfl (heq_of_eq (A.baseChange_comp b c))
  refine CategoryTheory.Functor.ext objects ?_
  intro A B f
  apply hom_ext
  intro K inst alg s x
  simp only [Functor.comp_map, comp_apply, eqToHom_apply]
  change ((f.val.semanticBaseChange b).semanticBaseChange c).app K s x =
    (f.val.semanticBaseChange (c.comp b)).app K s x
  rw [NaturalLinearStateFamily.semanticBaseChange_comp]

/-- The actual covariant coefficient functor, with its existing strict unit and composition comparisons. -/
def coefficients : CommRingCat.{u} ⥤ Cat.{u+1,u+1} where
  obj R := Cat.of (NaturalModels R T)
  map b := (coefficientChange T b.hom).toCatHom
  map_id _ := Cat.ext (coefficientChange_id T)
  map_comp b c := Cat.ext (coefficientChange_comp T b.hom c.hom).symm

end NaturalModels

variable {R S : Type u} [CommRing R] [CommRing S] {T W : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty W.signature.Rel] [IsEmpty W.signature.Partial]

/-- The full native theory/coefficient square acts on all models and all noninvertible natural linear maps. -/
theorem interpretation_coefficient_square (i : Interpretation T W) (b : R →+* S) :
    interpretationPullbackFunctor i ⋙ NaturalModels.coefficientChange T b =
      NaturalModels.coefficientChange W b ⋙ interpretationPullbackFunctor i := by
  have objects (A : NaturalModels R W) :
      (interpretationPullbackFunctor i ⋙ NaturalModels.coefficientChange T b).obj A =
        (NaturalModels.coefficientChange W b ⋙ interpretationPullbackFunctor i).obj A := by
    rcases A with ⟨rank, A⟩
    change (⟨rank ∘ i.onSort, (A.interpretationPullback i).baseChange b⟩ : NaturalModels S T) =
      ⟨rank ∘ i.onSort, (A.baseChange b).interpretationPullback i⟩
    exact Sigma.ext rfl (heq_of_eq (NaturalModel.interpretationPullback_baseChange i A b).symm)
  refine CategoryTheory.Functor.ext objects ?_
  intro A B f
  apply NaturalModels.hom_ext
  intro K inst alg s x
  simp only [Functor.comp_map, NaturalModels.comp_apply, NaturalModels.eqToHom_apply]; rfl

/-- Assemble actual coefficient functors and the original quotient theory pullbacks into native rows. -/
def polynomialRows : TheoryRows CommRingCat.{u} PolynomialTheory.{u}ᵒᵖ where
  coeff T := (NaturalModels.coefficients T.unop.obj).toPseudoFunctor'
  pull R {X Y} i := (PolynomialTheory.modelPullback (R := R) i.unop).toCatHom
  pull_id R X := Cat.ext (PolynomialTheory.modelPullback_id X.unop)
  pull_comp R {_X _Y _Z} f g := Cat.ext (PolynomialTheory.modelPullback_comp g.unop f.unop)
  square {R S} b {X Y} i := by
    apply Cat.ext
    change PolynomialTheory.modelPullback (R := R) i.unop ⋙
        NaturalModels.coefficientChange Y.unop.obj b.hom =
      NaturalModels.coefficientChange X.unop.obj b.hom ⋙ PolynomialTheory.modelPullback (R := S) i.unop
    exact Quotient.inductionOn
      (motive := fun a : Y.unop.obj ⟶ X.unop.obj =>
        PolynomialTheory.modelPullback (R := R) (ObjectProperty.homMk a : Y.unop ⟶ X.unop) ⋙
            NaturalModels.coefficientChange Y.unop.obj b.hom =
          NaturalModels.coefficientChange X.unop.obj b.hom ⋙
            PolynomialTheory.modelPullback (R := S) (ObjectProperty.homMk a : Y.unop ⟶ X.unop))
      i.unop.hom (fun j => interpretation_coefficient_square j b.hom)

/-- Coefficient units are natural in every actual quotient theory arrow. -/
theorem polynomial_unit_natural (R : CommRingCat.{u}) : polynomialRows.UnitNatural R := by
  apply polynomialRows.unitOfTransport R
  intro T
  exact ⟨(NaturalModels.coefficients T.unop.obj).map_id R, rfl⟩

/-- Coefficient compositors are natural in theory by the actual coefficient functor's composition law. -/
theorem polynomial_comp_natural {R S E : CommRingCat.{u}} (b : R ⟶ S) (c : S ⟶ E) :
    polynomialRows.CompNatural b c := by
  apply polynomialRows.compOfTransport b c
  intro T
  exact ⟨(NaturalModels.coefficients T.unop.obj).map_comp b c, rfl⟩

/-- Setting 7.1's polynomial family, with native η, κ, χ and all their coherence generated by existing assembly. -/
def polynomialCoefficientFamily : CoefficientTheoryFamily CommRingCat.{u} PolynomialTheory.{u} :=
  polynomialRows.assemble polynomial_unit_natural polynomial_comp_natural

/-- Each fiber is exactly the independent rank-and-model category with all primitive-preserving natural linear maps. -/
theorem polynomialCoefficientFamily_fiber (R : CommRingCat.{u}) (T : PolynomialTheory.{u}) :
    polynomialCoefficientFamily.fiber R T = Cat.of (NaturalModels R T.obj) := rfl

/-- Actual raw representatives read the original general typed natural-model pullback. -/
theorem polynomialCoefficientFamily_theoryPullback (R : CommRingCat.{u})
    {T W : PolynomialTheory.{u}} (i : Interpretation T.obj W.obj) :
    polynomialCoefficientFamily.theoryPullback R (ObjectProperty.homMk (Theory.ofInterpretation i)) =
      interpretationPullbackFunctor i := rfl

/-- Coefficient transport reads the same original base-change functor on every object and arrow. -/
theorem polynomialCoefficientFamily_coefficientChange {R S : CommRingCat.{u}} (b : R ⟶ S)
    (T : PolynomialTheory.{u}) :
    polynomialCoefficientFamily.coefficientChange b T = NaturalModels.coefficientChange T.obj b.hom := rfl

/-- The actual interchange is the isomorphism generated by the native whole-functor square. -/
theorem polynomialCoefficientFamily_interchange {R S : CommRingCat.{u}} (b : R ⟶ S)
    {T W : PolynomialTheory.{u}} (i : Interpretation T.obj W.obj) :
    polynomialCoefficientFamily.interchange b (ObjectProperty.homMk (Theory.ofInterpretation i)) =
      eqToIso (interpretation_coefficient_square i b.hom) :=
  polynomialRows.readInterchange polynomial_unit_natural polynomial_comp_natural b
    (ObjectProperty.homMk (Theory.ofInterpretation i))

/-- The theory unit is the actual identity-pullback equality on the whole polynomial model category. -/
theorem polynomialCoefficientFamily_theoryUnit (R : CommRingCat.{u}) (T : PolynomialTheory.{u}) :
    polynomialCoefficientFamily.theoryUnit R T =
      eqToIso (PolynomialTheory.modelPullback_id (R := R) T).symm :=
  polynomialRows.readUnit polynomial_unit_natural polynomial_comp_natural R T

/-- The theory compositor is the actual quotient pullback-composition equality on every natural map. -/
theorem polynomialCoefficientFamily_theoryComposition (R : CommRingCat.{u})
    {T W E : PolynomialTheory.{u}} (i : T ⟶ W) (j : W ⟶ E) :
    polynomialCoefficientFamily.theoryComposition R i j =
      eqToIso (PolynomialTheory.modelPullback_comp (R := R) i j).symm :=
  polynomialRows.readComp polynomial_unit_natural polynomial_comp_natural R i j

/-- Coefficient units are the original ordinary coefficient functor's unit comparisons. -/
theorem polynomialCoefficientFamily_coefficientUnit (R : CommRingCat.{u}) (T : PolynomialTheory.{u}) :
    polynomialCoefficientFamily.coefficientUnit R T =
      eqToIso (congrArg Cat.Hom.toFunctor ((NaturalModels.coefficients T.obj).map_id R)) :=
  (polynomialRows.readCoeffUnit polynomial_unit_natural polynomial_comp_natural R T).trans
    (TheoryRows.natIso_transport ((NaturalModels.coefficients T.obj).map_id R))

/-- Coefficient compositors are the original whole ordinary functor composition comparisons. -/
theorem polynomialCoefficientFamily_coefficientComposition {R S E : CommRingCat.{u}}
    (b : R ⟶ S) (c : S ⟶ E) (T : PolynomialTheory.{u}) :
    polynomialCoefficientFamily.coefficientComposition b c T =
      eqToIso (congrArg Cat.Hom.toFunctor ((NaturalModels.coefficients T.obj).map_comp b c)).symm :=
  (polynomialRows.readCoeffComp polynomial_unit_natural polynomial_comp_natural b c T).trans
    (TheoryRows.natIso_transport_symm ((NaturalModels.coefficients T.obj).map_comp b c))

end SHIGURE.PolynomialRealizations
