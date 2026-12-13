import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryNerve
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryTransportReadout
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedContextRawPathCoherence
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSegalTransport
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveWitnessTransport

/-! # Actual coefficient and retained-context transport of the fixed Set nerve -/

universe u j h b bh

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory Opposite SetTheory SHIGURE.ConstrainedChanges

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
section Coefficients

variable (I : J ⥤ ClosedFixedTheory K) (D : Structure K)
variable (B : Type b) [Category.{bh} B] {Q Q' : B} (v : Q ⟶ Q')

/-- Use the actual nominal Set coefficient map on the whole nerve. -/
def coefficientNerve (n : ℕ) : Nerve I D n ⥤ Nerve I D n :=
  changeNerveMap (coefficientTotal I D B v) n

/-- The whole nominal coefficient nerve map acts by identity. -/
def coefficientNerveId (n : ℕ) : coefficientNerve I D B v n ≅ 𝟭 (Nerve I D n) :=
  changeNerveMapIso (eqToIso (coefficientTotal_eq I D B v)) n ≪≫ changeNerveMapId _ n

/-- Nominal coefficient transport acts on all original raw paths. -/
def coefficientPaths (n : ℕ) : RawPaths I D n ⥤ RawPaths I D n :=
  generalPathMap (rawEvaluation I D) (rawEvaluation I D) (coefficientTotal I D B v)
    (𝟭 (RawGroupoid I D)) (Functor.leftUnitor _ ≪≫ (rawCoefficientEvaluationIso I D B v).symm) n

/-- The raw-path equivalence commutes with the actual Set coefficient transport. -/
def coefficientNerve_naturality (n : ℕ) :
    coefficientPaths I D B v n ⋙ (rawPathsEquivalence I D n).functor ≅
      (rawPathsEquivalence I D n).functor ⋙ coefficientNerve I D B v n := by
  rw [rawPathsEquivalence_functor]
  exact generalPathToChangeNerveNaturality (rawEvaluation I D) (rawEvaluation I D)
    (coefficientTotal I D B v) (𝟭 _) (Functor.leftUnitor _ ≪≫ (rawCoefficientEvaluationIso I D B v).symm) n

/-- Every simplex operation commutes with the complete coefficient transport. -/
theorem coefficientNerve_simplex {m n : SimplexCategory} (θ : m ⟶ n) :
    coefficientNerve I D B v n.len ⋙ changeNerveSimplexMap (TotalCategory (semantics I D)) θ =
      changeNerveSimplexMap (TotalCategory (semantics I D)) θ ⋙ coefficientNerve I D B v m.len :=
  changeNerveMap_simplex (coefficientTotal I D B v) θ

end Coefficients

namespace Retained

variable {S : ChosenInterpretations.{u} J} {U V : S.ClosedContextFamily} {inside : U ≤ V}
variable (R : Retained (K := K) S U V inside) (D : Structure K)

/-- Reverse the given inclusion of named contexts to index restriction on both raw paths and the
nerve in Theorem 7.7. -/
private abbrev namedContextArrow :
    op R.largeContext ⟶ op R.smallContext := (homOfLE R.namedInclusion).op

/-- Restrict every original state and comparison by the coherent named
context diagram. -/
abbrev contextNerve (n : ℕ) : Nerve R.large D n ⥤ Nerve R.small D n :=
  ((NamedContext.nerveRows (S := S) D n).map (namedContextArrow R)).toFunctor

/-- The coherent named diagram acts by the original total functor on the complete nerve. -/
theorem contextNerve_eq (n : ℕ) :
    R.contextNerve D n = changeNerveMap (R.contextTotal D) n :=
  congrArg (fun a => changeNerveMap (StrictSetRowTransport.total a) n) (R.restrictRow_eq D)

/-- The pairwise action is the coherent named restriction on every original
raw path edge and comparison. -/
abbrev contextPaths (n : ℕ) :=
  NamedContext.contextPathTransport D (namedContextArrow R) n

/-- The named raw path evaluation gives the actual retained context transport
on complete chains and their comparisons. -/
abbrev contextNerve_naturality (n : ℕ) :=
  NamedContext.contextPathNaturality D (namedContextArrow R) n

/-- The specified gluing iso is transported by the actual context functor. -/
def contextNerve_segal (n : ℕ) :
    R.contextNerve D (n + 2) ⋙ (changeNerveSegalStep (TotalCategory (semantics R.small D)) n).functor ≅
      (changeNerveSegalStep (TotalCategory (semantics R.large D)) n).functor ⋙
        changeNervePairMap (R.contextTotal D) n := by
  rw [R.contextNerve_eq D (n + 2)]
  exact changeNerveSegalStep_naturality (R.contextTotal D) n

/-- Every face and degeneracy, including those composing noninvertible
adjacent arrows, commutes with the actual supported restriction. -/
theorem contextNerve_simplex {m n : SimplexCategory} (θ : m ⟶ n) :
    R.contextNerve D n.len ⋙ changeNerveSimplexMap (TotalCategory (semantics R.small D)) θ =
      changeNerveSimplexMap (TotalCategory (semantics R.large D)) θ ⋙ R.contextNerve D m.len := by
  simpa only [R.contextNerve_eq] using changeNerveMap_simplex (R.contextTotal D) θ

/-- The actual nominal coefficient and supported context transports
commute on all finite chains and every comparison. -/
def coefficientContextNerve (B : Type b) [Category.{bh} B] {Q Q' : B}
    (v : Q ⟶ Q') (n : ℕ) :
    coefficientNerve R.large D B v n ⋙ R.contextNerve D n ≅
      R.contextNerve D n ⋙ coefficientNerve R.small D B v n := by
  rw [R.contextNerve_eq D n]
  exact (changeNerveMapComp _ _ n).symm ≪≫
    changeNerveMapIso (eqToIso (R.coefficient_context_total D B v).symm) n ≪≫
    changeNerveMapComp _ _ n

end Retained
end SHIGURE.SemanticChanges.NativeSetFixedTheory
