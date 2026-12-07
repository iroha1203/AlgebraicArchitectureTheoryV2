import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTranslatedObservation

/-! # Designated native tensor observations when the theory map merges sort names -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory TensorRealization NativeTensorObservation

variable {k : Type u} [CommRing k] {P Q : Presentation k} {O K : Signature.{u}}

/-- The named reduct is the original model restricted at the declared primitive names. -/
theorem namesReduct_native (a : SignatureNames O P.signature) (R : CommAlgCat.{u} k)
    (A : Models P R) : (namesReduct a R).obj A = A.obj.restrict a :=
  structurePullback_ofNames a A.obj

/-- Interpret the chosen names in the actual native target of the original theory map.
The source and target name maps may identify sorts. -/
theorem observationNames_eq_of_pullback (i : Interpretation P Q)
    (a : SignatureNames O P.signature) (b : SignatureNames O Q.signature)
    (program : ComparisonWitness (i.comp (namesInterpretation a a)) (namesInterpretation a b))
    (R : CommAlgCat.{u} k) {X : Models P R} {B : Models Q R}
    (original : X = (modelPullback i R).obj B) :
    (namesReduct a R).obj X = (namesReduct b R).obj B :=
  (congrArg (namesReduct a R).obj original).trans
    (Functor.congr_obj (namesWitnessPullbackSquare i a b program R) B)

/-- The actual horizontal state map supplies every named argument through its original sort
component. The read is the designated primitive in the original target, transported along
the original program comparison and evaluated in the prescribed fixed result module. -/
theorem translatedObservationNames_map
    (i : Interpretation P Q) (a : SignatureNames O P.signature) (b : SignatureNames O Q.signature)
    (program : ComparisonWitness (i.comp (namesInterpretation a a)) (namesInterpretation a b))
    (n : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    {data : TensorStructure R K} {A X : FixedModels n R data} {B : Models Q R}
    (original : X.val = (modelPullback i R).obj B) (h : A ⟶ X)
    (o : O.Total) {r : K.SortType} (named : a.onSort (O.totalArity o).output = n.val.onSort r)
    (x : Input ((namesReduct a R).obj A.val) o) :
    transportedRead (observationNames_eq_of_pullback i a b program R original) o
      (fixedObservationOutput n R X named) (fun p => h.val.hom.onSort (a.onSort p.1) (x p)) =
    totalRead ((namesReduct a R).obj A.val) o (fixedObservationOutput n R A named) x :=
  (transportedRead_eq (observationNames_eq_of_pullback i a b program R original) o
      (fixedObservationOutput n R X named) _).trans
    (totalRead_map ((namesReduct a R).map h.val) o
      (fixedObservationOutput n R A named) (fixedObservationOutput n R X named)
      (fixedObservationOutput_map n R h named) x)

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory.Specified

open CategoryTheory TensorRealization NativeTensorObservation

variable {k : Type u} [CommRing k] {P Q : Presentation k} {O K : Signature.{u}}

/-- The visible total operations come directly from the original specified diagram at the named primitives. -/
theorem namesReduct_native (a : SignatureNames O P.signature) (R : CommAlgCat.{u} k)
    (A : Models P R) :
    ((RawShared.namesReduct a R).obj A).toTensorStructure = A.obj.toTensorStructure.restrict a :=
  structurePullback_ofNames a A.obj.toTensorStructure

/-- The actual specified pullback reads the original named target, even when several observed
sorts name the same carrier. Any relation or partial names in the chosen vocabulary travel with
the original interpretation. -/
theorem observationNames_eq_of_pullback (i : Interpretation P Q)
    (a : SignatureNames O P.signature) (b : SignatureNames O Q.signature)
    (program : TensorTheory.ComparisonWitness
      (i.comp (RawShared.namesInterpretation a)).program (RawShared.namesInterpretation b).program)
    (relations : ∀ r, i.relation (a.onRel r) = b.onRel r)
    (partials : ∀ p, i.partialOp (a.onPartial p) = b.onPartial p)
    (R : CommAlgCat.{u} k) {X : Models P R} {B : Models Q R}
    (original : X = (pullback i R).obj B) :
    ((RawShared.namesReduct a R).obj X).toTensorStructure =
      ((RawShared.namesReduct b R).obj B).toTensorStructure :=
  congrArg TensorDomainStructure.toTensorStructure
    ((congrArg (RawShared.namesReduct a R).obj original).trans
      (Functor.congr_obj (RawShared.namesPullbackSquare i a b program relations partials R) B))

/-- The complete original specified-domain state map gives the designated native target read
on the original tuple, in its fixed result carrier. This uses the actual original map, including
its specified-domain compatibility, with no injectivity requirement on the observation names. -/
theorem translatedObservationNames_map
    (i : Interpretation P Q) (a : SignatureNames O P.signature) (b : SignatureNames O Q.signature)
    (program : TensorTheory.ComparisonWitness
      (i.comp (RawShared.namesInterpretation a)).program (RawShared.namesInterpretation b).program)
    (relations : ∀ r, i.relation (a.onRel r) = b.onRel r)
    (partials : ∀ p, i.partialOp (a.onPartial p) = b.onPartial p)
    (n : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    {data : TensorDomainStructure.Diagrams R K} {A X : FixedModels n R data} {B : Models Q R}
    (original : X.val = (pullback i R).obj B) (h : A ⟶ X)
    (o : O.Total) {r : K.SortType} (named : a.onSort (O.totalArity o).output = n.val.onSort r)
    (x : Input ((RawShared.namesReduct a R).obj A.val).toTensorStructure o) :
    transportedRead (observationNames_eq_of_pullback i a b program relations partials R original) o
      (fixedObservationOutput n R X named) (fun p => (h.val.hom.val (a.onSort p.1)).hom (x p)) =
    totalRead ((RawShared.namesReduct a R).obj A.val).toTensorStructure o
      (fixedObservationOutput n R A named) x :=
  (transportedRead_eq (observationNames_eq_of_pullback i a b program relations partials R original) o
      (fixedObservationOutput n R X named) _).trans
    (totalRead_map (TensorDomainStructure.forgetHom ((RawShared.namesReduct a R).map h.val)) o
      (fixedObservationOutput n R A named) (fixedObservationOutput n R X named)
      (fixedObservationOutput_map n R h named) x)

end SHIGURE.SemanticChanges.TensorTheory.Specified
