import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphCoherence
import Formal.SHIGURE.Part2.Tensor.CoefficientCoherence

/-! # Extending primitive operations on the quotient of formal generators (Theorem 22.2a)

## Implementation notes

The carrier uses the three relations on generators even at a nonflat
coefficient map. We use the universal tensor comparison to construct a
multilinear extension, and prove uniqueness on the presented modules.
This keeps the quotient on every sort and avoids choosing a formal sum
representing each argument. Nullary quantities use the same construction.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.PresentedExtension

open CategoryTheory TensorRealization
open scoped TensorProduct

variable {K : Type u} {R : Type u} [CommRing R]
    (S : Type u) [CommRing S] [Algebra R S]
    (M : K → ModuleCat.{u} R) {a : Arity K}

/-- At each sort take formal sums with the additive, zero and scalar relations. -/
def carriers (s : K) : ModuleCat.{u} S :=
  ModuleCat.of S (Presented R S (M s))

/-- Extend an operation to the presented input modules and keep a presented output. -/
def operation (f : TensorOperation R M a) : TensorOperation S (carriers S M) a :=
  (tensorEquiv R S (M a.output)).symm.toLinearMap.compMultilinearMap
    ((extendOperation R M S f).compLinearMap fun i =>
      (tensorEquiv R S (M i.1)).toLinearMap)

/-- The comparison with the tensor model commutes with every operation value. -/
theorem operation_square (f : TensorOperation R M a)
    (x : ∀ i : TensorPosition a.inputs, carriers S M i.1) :
    tensorEquiv R S (M a.output) (operation S M f x) =
      extendOperation R M S f (fun i => tensorEquiv R S (M i.1) (x i)) :=
  (tensorEquiv R S (M a.output)).apply_symm_apply _

/-- On the class of a generator the original table determines the output class. -/
theorem operation_point (f : TensorOperation R M a) (x : ∀ i : TensorPosition a.inputs, M i.1) :
    operation S M f (fun i => point R S (M i.1) (x i)) =
      point R S (M a.output) (f x) := by
  apply (tensorEquiv R S (M a.output)).injective
  rw [operation_square, tensorEquiv_point]
  simp only [tensorEquiv_point, extendOperation_unit]

/-- No other multilinear operation has the prescribed values on all generating tuples. -/
theorem operation_unique (f : TensorOperation R M a)
    (g : TensorOperation S (carriers S M) a)
    (h : ∀ x : (i : TensorPosition a.inputs) → M i.1,
      g (fun i => point R S (M i.1) (x i)) = point R S (M a.output) (f x)) :
    g = operation S M f := by
  let fromTensor (i : TensorPosition a.inputs) :
      extendCarriers R M S i.1 →ₗ[S] carriers S M i.1 :=
    (tensorEquiv R S (M i.1)).symm.toLinearMap
  have h' : g.compLinearMap fromTensor = (operation S M f).compLinearMap fromTensor := by
    apply multilinear_ext_unit R M S (P := carriers S M a.output)
    intro x
    have e : (fun i => fromTensor i ((1 : S) ⊗ₜ[R] x i)) =
        fun i => point R S (M i.1) (x i) := by
      funext i
      exact (tensorEquiv R S (M i.1)).symm_apply_eq.mpr (tensorEquiv_point S (x i)).symm
    simp only [MultilinearMap.compLinearMap_apply, e, h, operation_point]
  apply MultilinearMap.ext
  intro x
  have eq := MultilinearMap.congr_fun h' (fun i => tensorEquiv R S (M i.1) (x i))
  have e : (fun i => fromTensor i (tensorEquiv R S (M i.1) (x i))) = x :=
    funext fun i => (tensorEquiv R S (M i.1)).symm_apply_apply _
  simpa only [MultilinearMap.compLinearMap_apply, e] using eq

variable {σ : Signature.{u}}

/-- Simultaneously extend the total operations and the quantities by their tables. -/
def structureOver (A : TensorStructure R σ) : TensorStructure S σ where
  carrier := carriers S A.carrier
  total n := operation S A.carrier (A.total n)
  quantity n := operation S A.carrier (A.quantity n)

/-- The tensor comparison is a structured map on every arity, including the empty one. -/
def toExtended (A : TensorStructure R σ) : structureOver S A ⟶ extendStructure R S A where
  onSort s := (tensorEquiv R S (A.carrier s)).toLinearMap
  preservesTotal n := operation_square S A.carrier (A.total n)
  preservesQuantity n := operation_square S A.carrier (A.quantity n)

/-- Tensor extension and the independent generator presentation are isomorphic. -/
def structureIso (A : TensorStructure R σ) : structureOver S A ≅ extendStructure R S A :=
  structureIsoOfCarrierEquiv (toExtended S A) (fun s => tensorEquiv R S (A.carrier s))
    (fun _ => rfl)

end SHIGURE.Reconstruction.PresentedExtension
