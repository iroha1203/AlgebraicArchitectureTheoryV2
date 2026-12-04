import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedPrimitives
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis

/-! # Generate the intrinsic multilinearity of a declared native operator

The full table is evaluated on pure basis tuples of the same candidate
operation. Its reconstructed multilinear map is compared with that operation
on arbitrary inputs. This generates a finite family indexed by the original
output coordinates, without making its table an additional parameter.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.NativeTyping
open MvPolynomial
open scoped BigOperators
open PolynomialDiagramSchema WrittenDiagram

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- Choose one coordinate in each ordered input slot of the primitive. -/
abbrev Slots (D : DiagramSignature) (f : Fin D.primitiveCount) :=
  (i : Fin (D.arity f)) → Fin (D.rank (D.input f i))

/-- The chosen coordinates specify a standard basis input in each slot of the primitive. -/
def basis {T : Type u} [CommRing T] (f : Fin D.primitiveCount) (b : Slots D f) (i : D.InputCoordinate f) : T :=
  if b i.1 = i.2 then 1 else 0

/-- Evaluate the primitive on an ordered tuple of vectors by flattening its input coordinates. -/
def operation (A : SemanticData D R) (f : Fin D.primitiveCount) {T : Type u} [CommRing T] [Algebra R T]
    (x : ∀ i, Fin (D.rank (D.input f i)) → T) : Fin (D.rank (D.output f)) → T :=
  fun j => (A.primitive f j).run (fun a => x a.1 a.2)

/-- Build the multilinear map on a test algebra determined by the primitive's values on tuples of
standard basis vectors. -/
def interpolate (A : SemanticData D R) (f : Fin D.primitiveCount) (T : Type u) [CommRing T] [Algebra R T] :
    MultilinearMap T (fun i => Fin (D.rank (D.input f i)) → T) (Fin (D.rank (D.output f)) → T) :=
  ∑ b : Slots D f, (MultilinearMap.mkPiRing T (Fin (D.arity f)) (fun j => (A.primitive f j).run (basis f b))).compLinearMap
    (fun i => LinearMap.proj (b i))

/-- Each output of the interpolating map is the sum of its basis values weighted by the product of
the selected input coordinates. -/
theorem interpolate_apply (A : SemanticData D R) (f : Fin D.primitiveCount) (T : Type u) [CommRing T] [Algebra R T]
    (x : ∀ i, Fin (D.rank (D.input f i)) → T) (j : Fin (D.rank (D.output f))) :
    interpolate A f T x j = ∑ b : Slots D f, (∏ i, x i (b i)) * (A.primitive f j).run (basis f b) := by
  simp only [interpolate, MultilinearMap.sum_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, LinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The interpolating map agrees with the primitive at the tuple of standard basis vectors selected
by `b`. -/
theorem interpolate_basis (A : SemanticData D R) (f : Fin D.primitiveCount) (T : Type u) [CommRing T] [Algebra R T]
    (b : Slots D f) :
    interpolate A f T (fun i z => basis f b ⟨i,z⟩) = operation A f (fun i z => basis f b ⟨i,z⟩) := by
  classical
  funext j
  rw [interpolate_apply, Finset.sum_eq_single b]
  · have diagonal (i : Fin (D.arity f)) :
        basis (T := T) f b (⟨i, b i⟩ : D.InputCoordinate f) = 1 := if_pos rfl
    change (∏ i, basis (T := T) f b (⟨i, b i⟩ : D.InputCoordinate f)) *
        (A.primitive f j).run (basis f b) = (A.primitive f j).run (basis f b)
    simp only [diagonal, Finset.prod_const_one, one_mul]
  · intro a _ ha
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    have zero : (∏ i, basis (T := T) f b (⟨i,a i⟩ : D.InputCoordinate f)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (Ne.symm hi))
    rw [zero,zero_mul]
  · simp

/-- Intrinsic semantic typing on all test algebras. A multilinear completion
is a conclusion proved from the generated equations. -/
def Multilinear (A : SemanticData D R) (f : Fin D.primitiveCount) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T],
    ∃ F : MultilinearMap T (fun i => Fin (D.rank (D.input f i)) → T) (Fin (D.rank (D.output f)) → T),
      ∀ x, F x = operation A f x

/-- The interpolation agrees with the primitive on all inputs and test algebras exactly when the
primitive is multilinear on each test algebra. -/
theorem interpolate_eq_iff (A : SemanticData D R) (f : Fin D.primitiveCount) :
    (∀ (T : Type u) [CommRing T] [Algebra R T] x, interpolate A f T x = operation A f x) ↔ Multilinear A f := by
  refine ⟨fun h T _ _ => ⟨_, h T⟩, ?_⟩
  intro h T _ _ x
  obtain ⟨F,hF⟩ := h T
  have eqn : interpolate A f T = F := by
    apply Module.Basis.ext_multilinear (fun i => Pi.basisFun T (Fin (D.rank (D.input f i))))
    intro b
    have grid (i : Fin (D.arity f)) :
        Pi.basisFun T _ (b i) = fun z => basis f b (⟨i,z⟩ : D.InputCoordinate f) := by
      ext z
      simp [Pi.basisFun_apply, Pi.single_apply, basis, eq_comm]
    rw [funext grid, hF]
    exact interpolate_basis A f T b
  rw [eqn, hF]

/-- Transport multilinearity across a semantic comparison by conjugating the multilinear map with
the input and output linear equivalences. -/
theorem multilinear_of_comparison {A B : SemanticData D R} (g : SemanticComparison A B) {f : Fin D.primitiveCount}
    (h : Multilinear A f) : Multilinear B f := by
  intro T _ _
  obtain ⟨F,hF⟩ := h T
  let pre (i : Fin (D.arity f)) := (g.onCarrier (S := T) (D.input f i)).symm.toLinearMap
  refine ⟨(g.onCarrier (S := T) (D.output f)).toLinearMap.compMultilinearMap (F.compLinearMap pre), ?_⟩
  intro x
  let y (a : D.InputCoordinate f) := pre a.1 (x a.1) a.2
  change g.onCarrier _ (F (fun i => pre i (x i))) = operation B f x
  rw [hF]
  have H := g.primitive f y
  simpa only [y,pre,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,operation] using H

private def formal (f : Fin D.primitiveCount) : MvPolynomial (D.InputCoordinate f ⊕ Slots D f) k :=
  ∑ b : Slots D f, (∏ i, X (.inl (⟨i,b i⟩ : D.InputCoordinate f))) * X (.inr b)

/-- Write the coordinate equation asserting that the primitive equals the sum of its basis values
weighted by the input coordinates. -/
def row (f : Fin D.primitiveCount) (j : Fin (D.rank (D.output f))) : ScalarEquation D k :=
  let η := Fintype.equivFin (D.InputCoordinate f)
  let arg : D.InputCoordinate f ⊕ Slots D f → D.CoordinateTerm k (Fintype.card (D.InputCoordinate f)) :=
    Sum.elim (fun a => .variable (η a)) (fun b => .primitive f (fun a => .scalar (basis f b a)) j)
  ⟨_, .primitive f (fun a => .variable (η a)) j, substituteScalar arg (PolynomialExpression.encode (formal f))⟩

/-- The right-hand side of the row evaluates to the interpolating multilinear map in the numbered
input coordinates. -/
theorem row_value (A : SemanticData D R) (c : k →+* R) (f : Fin D.primitiveCount) (j : Fin (D.rank (D.output f)))
    (T : Type u) [CommRing T] [Algebra R T] (z : Fin (Fintype.card (D.InputCoordinate f)) → T) :
    A.eval c z (row f j).rhs = interpolate A f T (fun i l => z (Fintype.equivFin _ (⟨i,l⟩ : D.InputCoordinate f))) j := by
  have basisMap (b : Slots D f) (a : D.InputCoordinate f) :
      algebraMap R T (c (basis (T := k) f b a)) = basis f b a := by
    simp only [basis, apply_ite c, apply_ite (algebraMap R T), map_one, map_zero]
  simp only [row, substituteScalar_eval, PolynomialExpression.normalize_encode, formal, map_sum, map_mul,
    map_prod, MvPolynomial.map_X, aeval_X, Sum.elim_inl, Sum.elim_inr, SemanticData.eval, basisMap, interpolate_apply]

/-- All coordinate rows hold exactly when the original natural primitive is multilinear on every
test algebra. -/
theorem rows_iff (A : SemanticData D R) (c : k →+* R) (f : Fin D.primitiveCount) :
    (∀ j, (row f j).Holds c A) ↔ Multilinear A f := by
  rw [← interpolate_eq_iff]
  let η := Fintype.equivFin (D.InputCoordinate f)
  constructor
  · intro h T _ _ x
    funext j
    let z n := let a := η.symm n; x a.1 a.2
    have H := h j T z
    rw [row_value] at H
    change (A.primitive f j).run (fun a => z (η a)) =
      interpolate A f T (fun i l => z (η ⟨i, l⟩)) j at H
    have roundtrip (a : D.InputCoordinate f) : z (η a) = x a.1 a.2 :=
      congrArg (fun b : D.InputCoordinate f => x b.1 b.2) (η.symm_apply_apply a)
    simpa only [roundtrip, operation] using H.symm
  · intro h j T _ _ z
    rw [row_value, h]
    rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidates.NativeTyping
