import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphs
import Mathlib.LinearAlgebra.PiTensorProduct

/-! # From finite tables to operations on arbitrary tensor products (Theorem 22.2a)

## Implementation notes

An input names the elements in each typed position separately. We check the
singleton outputs under addition and scaling at one position. Storing a
linear map out of the tensor product as input would assume the extension
that the theorem constructs. We use mathlib's quotient `PiTensorProduct`
to perform the extension. Its universal property also handles nullary
operations, where the local tests impose no constraints on the output.
-/

noncomputable section
universe u v w z

namespace SHIGURE.Reconstruction.MultilinearGraphs

open FunctionGraph Function

variable (R : Type u) [CommRing R] {ι : Type v} (M : ι → Type w) (N : Type z)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [AddCommGroup N] [Module R N]

/-- The singleton outputs respect the two module operations at each input position. -/
structure Valid (g : FunctionGraph (∀ i, M i) N) : Prop where
  /-- Splitting an input as a sum splits the value as a sum. -/
  add : ∀ [DecidableEq ι] (x : ∀ i, M i) (i : ι) (a b : M i),
    value g (update x i (a + b)) = value g (update x i a) + value g (update x i b)
  /-- A scalar in one input moves to the output. -/
  smul : ∀ [DecidableEq ι] (x : ∀ i, M i) (i : ι) (r : R) (a : M i),
    value g (update x i (r • a)) = r • value g (update x i a)

/-- A coherent total graph satisfying the position tests. -/
abbrev Table := {g : FunctionGraph (∀ i, M i) N // Valid R M N g}

variable {R M N}

/-- Assemble a multilinear map using the unique outputs of the table. -/
def assemble (g : Table R M N) : MultilinearMap R M N where
  toFun := value g.val
  map_update_add' := g.property.add
  map_update_smul' := g.property.smul

/-- Read every finite part of the graph of a multilinear map. -/
def read (f : MultilinearMap R M N) : Table R M N :=
  ⟨ofFun f, by
    constructor
    · intro _ x i a b
      simp only [value_ofFun, f.map_update_add]
    · intro _ x i r a
      simp only [value_ofFun, f.map_update_smul]⟩

/-- The original finite graph tests exactly the values of the assembled operation. -/
theorem graph_iff (g : Table R M N) (x : ∀ i, M i) (y : N) :
    g.val.graph () x y ↔ assemble g x = y :=
  FunctionGraph.mem_iff g.val x y

/-- Reading and assembly recover both the operation and all finite entries. -/
def equiv (R : Type u) [CommRing R] (M : ι → Type w) (N : Type z)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [AddCommGroup N] [Module R N] :
    Table R M N ≃ MultilinearMap R M N where
  toFun := assemble
  invFun := read
  left_inv g := Subtype.ext (ofFun_value g.val)
  right_inv f := MultilinearMap.ext (value_ofFun f)

/-- The unique linear extension of the finite graph to the tensor quotient. -/
def linear (g : Table R M N) : PiTensorProduct R M →ₗ[R] N :=
  PiTensorProduct.lift (assemble g)

/-- The extension has exactly the recorded output on a pure tensor. -/
@[simp] theorem linear_tprod (g : Table R M N) (x : ∀ i, M i) :
    linear g (PiTensorProduct.tprod R x) = value g.val x :=
  PiTensorProduct.lift.tprod _

/-- A linear extension satisfying even just the singleton entries is forced. -/
theorem unique_linear (g : Table R M N) (f : PiTensorProduct R M →ₗ[R] N)
    (h : ∀ x, g.val.graph () x (f (PiTensorProduct.tprod R x))) : f = linear g :=
  PiTensorProduct.lift.unique (φ := assemble g)
    (fun x => ((graph_iff g x _).mp (h x)).symm)

/-- Every linear map on the tensor quotient corresponds to one complete family of finite tables. -/
def tensorEquiv (R : Type u) [CommRing R] (M : ι → Type w) (N : Type z)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [AddCommGroup N] [Module R N] :
    Table R M N ≃ (PiTensorProduct R M →ₗ[R] N) :=
  (equiv R M N).trans PiTensorProduct.lift.toEquiv

/-- The primitive preservation test is equivalent to the entire square of
linear maps, including arbitrary finite linear combinations of pure tensors. -/
theorem preserves_iff {M' : ι → Type w} {N' : Type z} [∀ i, AddCommGroup (M' i)]
    [∀ i, Module R (M' i)] [AddCommGroup N'] [Module R N']
    (g : Table R M N) (h : Table R M' N') (a : ∀ i, M i →ₗ[R] M' i) (b : N →ₗ[R] N') :
    (∀ x, b (value g.val x) = value h.val (fun i => a i (x i))) ↔
      b.comp (linear g) = (linear h).comp (PiTensorProduct.map a) := by
  constructor
  · intro e
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change b (linear g (PiTensorProduct.tprod R x)) =
      linear h (PiTensorProduct.map a (PiTensorProduct.tprod R x))
    rw [PiTensorProduct.map_tprod, linear_tprod, linear_tprod, e]
  · intro e x
    have w := DFunLike.congr_fun e (PiTensorProduct.tprod R x)
    simpa only [LinearMap.comp_apply, linear_tprod, PiTensorProduct.map_tprod] using w

/-- The zero function satisfies the position tests in every arity. -/
theorem zero_valid : Valid R M N (ofFun fun _ => (0 : N)) := by
  constructor <;> intros <;> simp

/-- The constant one function fails even on a single integer input. -/
theorem one_invalid : ¬ Valid ℤ (fun _ : Unit => ℤ) ℤ (ofFun fun _ => (1 : ℤ)) := by
  intro h
  have e := h.smul (fun _ => 0) () 0 0
  simp at e

end SHIGURE.Reconstruction.MultilinearGraphs
