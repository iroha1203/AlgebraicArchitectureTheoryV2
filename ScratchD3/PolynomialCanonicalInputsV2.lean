import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramFamilyIntegration
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitivePolynomialDiagramExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalPolynomialContextFamily

/-! # Canonical actual polynomial inputs of D3

The canonical coefficient family is restriction AFTER total:
T.comp (totalCoefficientFamily polynomialCoefficientFamily). Its original
coefficient/theory modifications are kept in that order. Original models/H
construct primitive records in each same native row. The shared same-eS factory
can then generate record-family transport internally; no second family
identification or completed coherence is an input here. This gate does not
use the unaccepted Execution reader or the obsolete pre-total restriction.
-/

universe u j hj t ht
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Bicategory Opposite
open PolynomialRealizations SemanticChanges NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- POL-T's canonical total family is restricted to the original algebras
AFTER N2 totalizes the native coefficient/theory family. -/
def polynomialCanonicalMeaning (R : Type u) [CommRing R] :=
  restrictRingCoefficientFamily (R := R) (totalCoefficientFamily polynomialCoefficientFamily)

/-- The original polynomial theory row at this actual coefficient algebra.
This is precisely the row used by the canonical family object's total category. -/
abbrev polynomialCanonicalRow (R : Type u) [CommRing R] (S : CommAlgCat.{u} R) :=
  polynomialCoefficientFamily.obj (.mk ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).obj S))

section OriginalPolynomialInputs
variable {R : Type u} [CommRing R] {J : Type j} [Category.{hj} J]
  (S : CommAlgCat.{u} R) (theories : J → PolynomialTheory.{u})
  (models : ∀ v, NaturalModels S (theories v).obj)
  (translations : ∀ {a b : J}, (a ⟶ b) → Interpretation (theories a).obj (theories b).obj)
  (maps : ∀ {a b : J} (f : a ⟶ b),
    NaturalLinearPrimitiveChange (translations f) (models a).2 (models b).2)

/-- The same original natural models and all raw H use D2's actual native
producer in the canonical row. No completed functor is accepted as an input. -/
def polynomialCanonicalPrimitiveData : PrimitiveTotalDiagramData (J := J) (polynomialCanonicalRow R S) :=
  naturalPolynomialPrimitiveDiagram (CommRingCat.of S) theories models translations maps

/-- The same original all-algebra H is recovered from the canonical row
by POL-T's existing primitive all-Hom classifier. -/
theorem polynomialCanonicalPrimitiveData_raw_H {a b : J} (f : a ⟶ b) :
    (naturalChangeHomEquiv (translations f) (models a).2 (models b).2).symm
      ((polynomialCanonicalPrimitiveData S theories models translations maps).state f) = maps f :=
  naturalPolynomialPrimitiveDiagram_raw_edge (CommRingCat.of S) theories models translations maps f

/-- Original quotient-base and η/κ equations construct the primitive
record in the same row; family transport is generated later by the shared reader. -/
def polynomialCanonicalPrimitiveRecord
    (law : PrimitiveDiagramRecordLaws (polynomialCanonicalRow R S)
      (polynomialCanonicalPrimitiveData S theories models translations maps)) :
    PrimitiveDiagramRecords (J := J) (polynomialCanonicalRow R S) :=
  ⟨polynomialCanonicalPrimitiveData S theories models translations maps, law⟩

end OriginalPolynomialInputs

section OriginalCanonicalCoefficientMap
variable {R : Type u} [CommRing R] {J : Type j} [Category.{hj} J]
  {S T : CommAlgCat.{u} R} (b : S ⟶ T)
  (D : PrimitiveDiagramRecords (J := J) (polynomialCanonicalRow R S))

/-- Every original ordinary H is acted on by the canonical total-family
map with its original native χ. Only the original coefficient algebra map
is sent through the forgetful functor; totalization is not reordered. -/
theorem polynomialCanonicalCoefficient_state {a c : J} (f : a ⟶ c) :
    (((polynomialCanonicalMeaning R).map b.toLoc).toFunctor.map (D.val.edge f)).fiber =
      (polynomialCoefficientFamily.coefficientChange
        ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map b) (D.val.edge f).base).map (D.val.edge f).fiber ≫
        (polynomialCoefficientFamily.interchange
          ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map b) (D.val.edge f).base).hom.app
            (D.val.vertex c).fiber :=
  totalCoefficientMap_state polynomialCoefficientFamily
    ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map b) (D.val.edge f)

end OriginalCanonicalCoefficientMap

section OriginalSupportedInputs
variable {I : Type t} [Category.{ht} I]
  (C : SetTheory.ChosenInterpretations.{u} I)
  [∀ i, IsEmpty (C.presentation i).signature.Rel]
  [∀ i, IsEmpty (C.presentation i).signature.Partial]
  (U : C.ClosedContextFamily)

/-- The actual supported family uses the same canonical order: totalize
the chosen original POL-T row, then restrict its coefficients to R-algebras. -/
def polynomialSupportedCanonicalMeaning (R : Type u) [CommRing R] :=
  restrictRingCoefficientFamily (R := R)
    (totalCoefficientFamily (ContextFamilies.chosenCoefficientFamily C U))

/-- The original supported theory row retains its same representative and
retained proof trees at the actual coefficient algebra. -/
abbrev polynomialSupportedCanonicalRow (R : Type u) [CommRing R] (S : CommAlgCat.{u} R) :=
  (ContextFamilies.chosenCoefficientFamily C U).obj
    (.mk ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).obj S))

variable {R : Type u} [CommRing R] {J : Type j} [Category.{hj} J]
  (S : CommAlgCat.{u} R) (indices : J → I)
  (models : ∀ v, NaturalModels S (Selected.theory (U.val (indices v))))
  (translations : ∀ {a b : J}, (a ⟶ b) → (indices a ⟶ indices b))
  (maps : ∀ {a b : J} (f : a ⟶ b),
    NaturalLinearPrimitiveChange (U.property.representative (translations f)).restrictedInterpretation
      (models a).2 (models b).2)

/-- Supported original models and H enter the canonical native row through
its actual chosen representative pullback, including arbitrary nonlinear typed terms. -/
def polynomialSupportedCanonicalData :
    PrimitiveTotalDiagramData (J := J) (polynomialSupportedCanonicalRow C U R S) where
  theory := indices
  model := models
  translation := translations
  state f := naturalChangeHomEquiv (U.property.representative (translations f)).restrictedInterpretation
    (models _).2 (models _).2 (maps f)

/-- The original selected natural H, on every coefficient algebra, is
returned by the actual chosen-row classifier without changing its support. -/
theorem polynomialSupportedCanonicalData_raw_H {a b : J} (f : a ⟶ b) :
    (naturalChangeHomEquiv (U.property.representative (translations f)).restrictedInterpretation
      (models a).2 (models b).2).symm
      ((polynomialSupportedCanonicalData C U S indices models translations maps).state f) = maps f :=
  (naturalChangeHomEquiv (U.property.representative (translations f)).restrictedInterpretation
    (models a).2 (models b).2).symm_apply_apply (maps f)

/-- The same supported original data and original η/κ equations produce
its primitive record; no completed model comparison or family certificate is input. -/
def polynomialSupportedCanonicalRecord
    (law : PrimitiveDiagramRecordLaws (polynomialSupportedCanonicalRow C U R S)
      (polynomialSupportedCanonicalData C U S indices models translations maps)) :
    PrimitiveDiagramRecords (J := J) (polynomialSupportedCanonicalRow C U R S) :=
  ⟨polynomialSupportedCanonicalData C U S indices models translations maps, law⟩

end OriginalSupportedInputs

namespace PolynomialCanonicalInputExamples
open PrimitivePolynomialDiagramExamples

/-- The existing original q(q(x)) primitive completion supplies its raw
record in the canonical coefficient row; no alternate fixture is constructed. -/
def nestedOriginalRecord : PrimitiveDiagramRecords (J := WalkingParallelPair)
    (polynomialCanonicalRow ℤ (CommAlgCat.of ℤ ℤ)) :=
  (primitiveCompletionOriginalRecord (naturalPolynomialDiagramSemantics scalars)
    (𝟭 WalkingParallelPair) nonlinearDiagram nonlinearPrimitive).fst

/-- The canonical input retains the same whole original nonlinear ordinary H. -/
theorem nestedOriginalRecord_edge : nestedOriginalRecord.val.edge WalkingParallelPairHom.left = nonlinearEdge :=
  nonlinear_edge_recovery

end PolynomialCanonicalInputExamples
end SHIGURE.ConstrainedChanges
