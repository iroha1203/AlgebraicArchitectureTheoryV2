import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorFixedObservationModels
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers

/-! # Translation of actual designated observations by the original tensor programs

A common sub-signature gives a short path to the designated evaluation when
its names remain injective. The named-observation API also reads the same
observation through a translation that identifies distinct input or output
sort names, while retaining the actual fixed vocabulary.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.NativeTensorObservation

open CategoryTheory TensorRealization

variable {R : Type u} [CommRing R] {O : Signature.{u}}

/-- The named observation arguments on the actual native carrier modules. -/
abbrev Input (M : TensorStructure R O) (o : O.Total) :=
  ∀ i : TensorPosition (O.totalArity o).inputs, M.carrier i.1

/-- The translated observation takes the very same input in the transported
native named reduct, with both result carriers read in the common module. -/
theorem read_congr {A B : TensorStructure R O} (same : A = B) (o : O.Total)
    {V : ModuleCat.{u} R} (left : A.carrier (O.totalArity o).output = V)
    (right : B.carrier (O.totalArity o).output = V) (x : Input A o) :
    totalRead B o right (cast (congrArg (fun M => Input M o) same) x) =
      totalRead A o left x := by
  cases same
  rfl

end SHIGURE.SemanticChanges.NativeTensorObservation

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory TensorRealization NativeTensorObservation

variable {k : Type u} [CommRing k] {P Q : Presentation k} {O K : Signature.{u}}

/-- A derivation comparing the restricted translation of the named observation
with the target's named observation identifies their full native reducts. -/
theorem designatedObservation_pullback (i : Interpretation P Q)
    (a : Subsignature O P.signature) (b : Subsignature O Q.signature)
    (law : ComparisonWitness (i.comp (sharedNameInterpretation a a)) (sharedNameInterpretation a b))
    (R : CommAlgCat.{u} k) (B : Models Q R) :
    (fixedReduct a R).obj ((modelPullback i R).obj B) = (fixedReduct b R).obj B :=
  Functor.congr_obj (fixedWitnessPullbackSquare i a b law R) B

/-- Every full native fixed map transports the observation's actual original named arguments. -/
theorem namedFixedObservation_map
    (n : Subsignature K P.signature) (a : Subsignature O P.signature) (R : CommAlgCat.{u} k)
    {data : TensorStructure R K} {A B : FixedModels n R data} (h : A ⟶ B) (o : O.Total)
    {r : K.SortType} (named : a.val.onSort (O.totalArity o).output = n.val.onSort r)
    (x : Input ((fixedReduct a R).obj A.val) o) :
    totalRead ((fixedReduct a R).obj B.val) o (fixedObservationOutput n R B named)
      (fun p => (((fixedReduct a R).map h.val).onSort p.1) (x p)) =
    totalRead ((fixedReduct a R).obj A.val) o (fixedObservationOutput n R A named) x :=
  totalRead_map ((fixedReduct a R).map h.val) o
    (fixedObservationOutput n R A named) (fixedObservationOutput n R B named)
    (fixedObservationOutput_map n R h named) x

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory.Specified

open CategoryTheory TensorRealization NativeTensorObservation

variable {k : Type u} [CommRing k] {P Q : Presentation k} {O K : Signature.{u}}

/-- The selected observation's original translation determines the native
reduct of the actual specified-domain pullback, by its chosen program derivation. -/
theorem designatedObservation_pullback (i : Interpretation P Q)
    (a : Subsignature O P.signature) (b : Subsignature O Q.signature)
    (law : TensorTheory.ComparisonWitness
      (i.comp (RawShared.inclusion a)).program (RawShared.inclusion b).program)
    (relations : ∀ r, i.relation (a.val.onRel r) = b.val.onRel r)
    (partials : ∀ p, i.partialOp (a.val.onPartial p) = b.val.onPartial p)
    (R : CommAlgCat.{u} k) (B : Models Q R) :
    (fixedReduct a R).obj ((pullback i R).obj B) = (fixedReduct b R).obj B :=
  Functor.congr_obj (RawShared.fixedPullbackSquare i a b law relations partials R) B

/-- Every original full specified-domain map preserves this named readout. -/
theorem namedFixedObservation_map
    (n : Subsignature K P.signature) (a : Subsignature O P.signature) (R : CommAlgCat.{u} k)
    {data : TensorDomainStructure.Diagrams R K} {A B : FixedModels n R data} (h : A ⟶ B)
    (o : O.Total) {r : K.SortType}
    (named : a.val.onSort (O.totalArity o).output = n.val.onSort r)
    (x : Input ((fixedReduct a R).obj A.val).toTensorStructure o) :
    totalRead ((fixedReduct a R).obj B.val).toTensorStructure o (fixedObservationOutput n R B named)
      (fun p => (((fixedReduct a R).map h.val).val p.1).hom (x p)) =
    totalRead ((fixedReduct a R).obj A.val).toTensorStructure o (fixedObservationOutput n R A named) x :=
  totalRead_map (TensorDomainStructure.forgetHom ((fixedReduct a R).map h.val)) o
    (fixedObservationOutput n R A named) (fixedObservationOutput n R B named)
    (fixedObservationOutput_map n R h named) x

end SHIGURE.SemanticChanges.TensorTheory.Specified
