import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantityModel
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMultilinearRows

/-! # Reconstruct the original native maps on the ordered tensor of finite free modules -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.NativeTyping
open SHIGURE.StackQuantities SHIGURE.SemanticChanges
open DeclaredQuantity
open scoped TensorProduct BigOperators
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
variable {kind : Fin D.primitiveCount → Bool}

/-- The original input-sort carriers in their prescribed coordinate chart. -/
def carriers (D : DiagramSignature) (R : Type u) [CommRing R] : AffineCarriers R (Sorts.{u} D) Sets where
  moduleCarrier s := ModuleCat.of R (Fin (D.rank s.down) → R)
  setCarrier := PEmpty.elim

/-- Tensor coordinate functional for one index in every original input occurrence. -/
def tensorCoordinate : {n : ℕ} → (a : Fin n → Fin D.carrierCount) → ((i : Fin n) → Fin (D.rank (a i))) →
    (domain D a).interpret (carriers D R) →ₗ[R] R
  | 0, _, _ => LinearMap.id
  | n + 1, a, b => TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (LinearMap.proj (b 0))
      (tensorCoordinate (fun i : Fin n => a i.succ) (fun i => b i.succ)))

/-- Extend the candidate's own basis values to a true linear functional on the tensor. -/
def tensorOutput (A : SemanticData D R) (f : Fin D.primitiveCount) (j : Fin (D.rank (D.output f))) :
    (domain D (D.input f)).interpret (carriers D R) →ₗ[R] R :=
  ∑ b : Slots D f, (A.primitive f j).run (S := R) (basis (T := R) f b) • tensorCoordinate (D.input f) b

/-- Assemble the reconstructed tensor-coordinate outputs into the vector-valued Part II primitive
interpretation. -/
def operators (A : SemanticData D R) : PrimitiveLinearInterpretation (carriers D R) (signature D kind) where
  map o := LinearMap.pi (fun j => tensorOutput A o.down.val j)

/-- Quotient and direct-sum assembly for the actual Part II quantity signature. -/
def quantitiesAt (A : SemanticData D R) : QuantityCandidate (operators (kind := kind) A) (quantities D k kind) R := by
  classical
  let ops := operators (kind := kind) A
  let Q := quantities D k kind
  let out (q : Q.Quantity) : (Q.type q).module (carriers D R) ops →ₗ[R] R :=
    ((Q.type q).differential.eval ops).range.liftQ (tensorOutput A q.down.val.1 q.down.val.2) (by
      apply LinearMap.range_le_ker_iff.mpr
      simp [Q,quantities, LinearExpression.eval])
  exact DFinsupp.lsum R out

/-- The reconstructed quantity candidate evaluates a Part II quantity generator by its original
tensor-coordinate linear functional. -/
theorem quantitiesAt_generator (A : SemanticData D R) (q : (quantities D k kind).Quantity)
    (x : (domain D (D.input q.down.val.1)).interpret (carriers D R)) :
    quantitiesAt (k := k) (kind := kind) A (quantityGenerator (operators A) (quantities D k kind) q x) =
      tensorOutput A q.down.val.1 q.down.val.2 x := by
  classical
  dsimp only [quantitiesAt, quantityGenerator, LinearMap.comp]
  change (DFinsupp.lsum R _) (DFinsupp.single (β := fun i =>
    ((quantities D k kind).type i).module (carriers D R) (operators A)) q
    (((((quantities D k kind).type q).differential.eval (operators A)).range.mkQ) x)) = _
  rw [DFinsupp.lsum_single]
  rfl

/-- Construct the finite free model from the candidate itself. Even an untyped
candidate supplies a basis table; exact recovery below characterizes the typed candidates. -/
def reconstructed (A : SemanticData D R) (hq : ∀ f, kind f = true → D.fixedSort (D.output f)) :
    Model D kind k R where
  carriers := carriers D R
  basis _s := Pi.basisFun R _
  operators := operators A
  values := quantitiesAt A
  fixed := hq

variable {T : Type u} [CommRing T] [Algebra R T]

/-- Extend a scalar-valued linear functional to the base-changed module using multiplication in the
test algebra. -/
def extend {M : Type u} [AddCommGroup M] [Module R M] (φ : M →ₗ[R] R) : T ⊗[R] M →ₗ[R] T :=
  TensorProduct.lift ((LinearMap.mul R T).compl₂ ((Algebra.linearMap R T).comp φ))

/-- On a pure tensor, the extended functional multiplies the test scalar by the image of the
original functional value. -/
theorem extend_tmul {M : Type u} [AddCommGroup M] [Module R M] (φ : M →ₗ[R] R) (t : T) (m : M) :
    extend φ (t ⊗ₜ[R] m) = t * algebraMap R T (φ m) := rfl

/-- Under tensor base change, the extension of the product functional evaluates to the product of
the two extended values. -/
theorem extend_tensor {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R) (x : T ⊗[R] M) (y : T ⊗[R] N) :
    extend (TensorProduct.lift ((LinearMap.mul R R).compl₁₂ φ ψ))
      ((TensorProduct.AlgebraTensorModule.distribBaseChange R T M N).symm (x ⊗ₜ[T] y)) =
      extend φ x * extend ψ y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul, zero_mul]
  | tmul a m =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero, mul_zero]
    | tmul b n =>
      change (b*a) * algebraMap R T ((φ m) * (ψ n)) =
        (a * algebraMap R T (φ m)) * (b * algebraMap R T (ψ n))
      rw [map_mul]
      ac_rfl
    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,mul_add,hy,hz]
  | add x z hx hz => simp only [TensorProduct.add_tmul,map_add,add_mul,hx,hz]

/-- The extended coordinate projection is the corresponding coordinate in the base-changed standard
basis. -/
theorem extend_coordinate {s : Fin D.carrierCount} (j : Fin (D.rank s))
    (x : T ⊗[R] (Fin (D.rank s) → R)) :
    extend (LinearMap.proj j) x = ((Pi.basisFun R _).baseChange T).equivFun x j := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [extend_tmul, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
      Pi.basisFun_repr, LinearMap.proj_apply, Algebra.smul_def]
    exact mul_comm _ _
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]

/-- Evaluate the extended output functional as a sum of extended tensor coordinates weighted by the
original basis values mapped to the test algebra. -/
theorem extend_output (A : SemanticData D R) (f : Fin D.primitiveCount) (j : Fin (D.rank (D.output f)))
    (v : T ⊗[R] (domain D (D.input f)).interpret (carriers D R)) :
    extend (tensorOutput A f j) v = ∑ b : Slots D f,
      algebraMap R T ((A.primitive f j).run (basis f b)) * extend (tensorCoordinate (D.input f) b) v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    simp only [extend_tmul, tensorOutput, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      map_sum, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ac_rfl
  | add x y hx hy => simp only [map_add,hx,hy,mul_add,Finset.sum_add_distrib]

end SHIGURE.ConstrainedChanges.PolynomialCandidates.NativeTyping
