import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorDesignatedObservation

/-! # The original fixed horizontal change preserves the actual translated observation -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.NativeTensorObservation

open CategoryTheory TensorRealization

variable {R : Type u} [CommRing R] {O : Signature.{u}}

/-- Read the designated target on the translated argument tuple, aligning only
the argument types and the common fixed result module. -/
def transportedRead {A B : TensorStructure R O} (same : A = B) (o : O.Total)
    {V : ModuleCat.{u} R} (output : A.carrier (O.totalArity o).output = V)
    (x : Input A o) : V :=
  totalRead B o ((congrArg (fun M => M.carrier (O.totalArity o).output) same.symm).trans output)
    (cast (congrArg (fun M => Input M o) same) x)

/-- The native equality of the two actual observation reducts preserves every readout. -/
theorem transportedRead_eq {A B : TensorStructure R O} (same : A = B) (o : O.Total)
    {V : ModuleCat.{u} R} (output : A.carrier (O.totalArity o).output = V)
    (x : Input A o) : transportedRead same o output x = totalRead A o output x :=
  read_congr same o output _ x

end SHIGURE.SemanticChanges.NativeTensorObservation

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory TensorRealization NativeTensorObservation

variable {k : Type u} [CommRing k] {P Q : Presentation k} {O K : Signature.{u}}

/-- A native pullback readout identifies the entire designated observation reduct. -/
theorem namedObservation_eq_of_pullback (i : Interpretation P Q)
    (a : Subsignature O P.signature) (b : Subsignature O Q.signature)
    (law : ComparisonWitness (i.comp (sharedNameInterpretation a a)) (sharedNameInterpretation a b))
    (R : CommAlgCat.{u} k) {X : Models P R} {B : Models Q R}
    (original : X = (modelPullback i R).obj B) :
    (fixedReduct a R).obj X = (fixedReduct b R).obj B :=
  (congrArg (fixedReduct a R).obj original).trans (designatedObservation_pullback i a b law R B)

/-- The sixth equation holds for an arbitrary actual ordinary tensor state map
into the actual pullback, using the designated target readout. -/
theorem translatedNamedObservation_map
    (i : Interpretation P Q) (a : Subsignature O P.signature) (b : Subsignature O Q.signature)
    (law : ComparisonWitness (i.comp (sharedNameInterpretation a a)) (sharedNameInterpretation a b))
    (n : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    {data : TensorStructure R K} {A X : FixedModels n R data} {B : Models Q R}
    (original : X.val = (modelPullback i R).obj B) (h : A ⟶ X)
    (o : O.Total) {r : K.SortType} (named : a.val.onSort (O.totalArity o).output = n.val.onSort r)
    (x : Input ((fixedReduct a R).obj A.val) o) :
    transportedRead (namedObservation_eq_of_pullback i a b law R original) o
      (fixedObservationOutput n R X named) (fun p => (((fixedReduct a R).map h.val).onSort p.1) (x p)) =
    totalRead ((fixedReduct a R).obj A.val) o (fixedObservationOutput n R A named) x :=
  (transportedRead_eq (namedObservation_eq_of_pullback i a b law R original) o
      (fixedObservationOutput n R X named) _).trans (namedFixedObservation_map n a R h o named x)

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory.Specified

open CategoryTheory TensorRealization NativeTensorObservation

variable {k : Type u} [CommRing k] {P Q : Presentation k} {O K : Signature.{u}}

/-- The translated native observation's tensor operations are those of the full target reduct. -/
theorem namedObservation_eq_of_pullback (i : Interpretation P Q)
    (a : Subsignature O P.signature) (b : Subsignature O Q.signature)
    (law : TensorTheory.ComparisonWitness
      (i.comp (RawShared.inclusion a)).program (RawShared.inclusion b).program)
    (relations : ∀ r, i.relation (a.val.onRel r) = b.val.onRel r)
    (partials : ∀ p, i.partialOp (a.val.onPartial p) = b.val.onPartial p)
    (R : CommAlgCat.{u} k) {X : Models P R} {B : Models Q R}
    (original : X = (pullback i R).obj B) :
    ((fixedReduct a R).obj X).toTensorStructure = ((fixedReduct b R).obj B).toTensorStructure :=
  congrArg TensorDomainStructure.toTensorStructure
    ((congrArg (fixedReduct a R).obj original).trans
      (designatedObservation_pullback i a b law relations partials R B))

/-- The sixth equation holds on every actual specified-domain fixed state map,
using the named observation on the original target and the full native H. -/
theorem translatedNamedObservation_map
    (i : Interpretation P Q) (a : Subsignature O P.signature) (b : Subsignature O Q.signature)
    (law : TensorTheory.ComparisonWitness
      (i.comp (RawShared.inclusion a)).program (RawShared.inclusion b).program)
    (relations : ∀ r, i.relation (a.val.onRel r) = b.val.onRel r)
    (partials : ∀ p, i.partialOp (a.val.onPartial p) = b.val.onPartial p)
    (n : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    {data : TensorDomainStructure.Diagrams R K} {A X : FixedModels n R data} {B : Models Q R}
    (original : X.val = (pullback i R).obj B) (h : A ⟶ X)
    (o : O.Total) {r : K.SortType} (named : a.val.onSort (O.totalArity o).output = n.val.onSort r)
    (x : Input ((fixedReduct a R).obj A.val).toTensorStructure o) :
    transportedRead (namedObservation_eq_of_pullback i a b law relations partials R original) o
      (fixedObservationOutput n R X named) (fun p => (((fixedReduct a R).map h.val).val p.1).hom (x p)) =
    totalRead ((fixedReduct a R).obj A.val).toTensorStructure o (fixedObservationOutput n R A named) x :=
  (transportedRead_eq (namedObservation_eq_of_pullback i a b law relations partials R original) o
      (fixedObservationOutput n R X named) _).trans (namedFixedObservation_map n a R h o named x)

end SHIGURE.SemanticChanges.TensorTheory.Specified
