import Formal.SHIGURE.Part3.SemanticChanges.NaturalPolynomialMaps
import Mathlib.Data.Finsupp.Weight
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Equivalence

/-!
# Normal polynomial candidates and independent natural diagrams

Definition 8.5 and Theorem 8.6.  A finite family of vertex/sort pairs is
flattened to a finite family of carrier labels.  Input positions still carry
their carrier label, including repeated inputs and empty arities.

## Implementation notes

Semantic records contain natural operations and natural linear maps.  Their
admissibility is stated by evaluation on every coefficient algebra.  In
particular it does not mention the image of a candidate evaluator.  Syntax
records use ordinary `MvPolynomial` normal forms and matrices; polynomial
normal forms are finite coefficient arrays, so no expression witness is
forgotten by evaluation.  Scalar coordinate terms encode the coordinates of
typed terms and words after their carrier types have been fixed.
-/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates

open scoped BigOperators

open CategoryTheory MvPolynomial
open SHIGURE.SemanticChanges

/-- Definition 8.5: finite typed carriers, primitive maps, edges, and fixed frames.
The carrier labels are the finite disjoint union of all vertex/sort pairs. -/
structure DiagramSignature where
  carrierCount : ℕ
  rank : Fin carrierCount → ℕ
  primitiveCount : ℕ
  arity : Fin primitiveCount → ℕ
  input : (f : Fin primitiveCount) → Fin (arity f) → Fin carrierCount
  output : Fin primitiveCount → Fin carrierCount
  degree : Fin primitiveCount → ℕ
  fixedSort : Fin carrierCount → Prop
  fixedPrimitive : Fin primitiveCount → Prop
  fixedPrimitive_input (f : Fin primitiveCount) : fixedPrimitive f →
    ∀ i, fixedSort (input f i)
  fixedPrimitive_output (f : Fin primitiveCount) : fixedPrimitive f → fixedSort (output f)
  edgeCount : ℕ
  source : Fin edgeCount → Fin carrierCount
  target : Fin edgeCount → Fin carrierCount
  fixedCount : ℕ
  fixedCarrier : Fin fixedCount → Fin carrierCount
  parameterCount : ℕ

namespace DiagramSignature

/-- Coordinate of a typed input tuple. -/
abbrev InputCoordinate (D : DiagramSignature) (f : Fin D.primitiveCount) :=
  Σ i : Fin (D.arity f), Fin (D.rank (D.input f i))

/-- The bounded monomials used by the normal-form candidate generator. -/
abbrev Monomial (D : DiagramSignature) (f : Fin D.primitiveCount) :=
  {ν : D.InputCoordinate f →₀ ℕ // ν.sum (fun _ n => n) ≤ D.degree f}

/-- The coefficient slots, all edge/frame entries, and retained parameters.
Inverse unit variables are separate, since their values are unique witnesses. -/
inductive Slot (D : DiagramSignature)
  | coefficient (f : Fin D.primitiveCount) (j : Fin (D.rank (D.output f)))
      (ν : D.Monomial f)
  | edge (e : Fin D.edgeCount) (i : Fin (D.rank (D.target e)))
      (j : Fin (D.rank (D.source e)))
  | frame (a : Fin D.fixedCount) (i j : Fin (D.rank (D.fixedCarrier a)))
  | frameInverse (a : Fin D.fixedCount) (i j : Fin (D.rank (D.fixedCarrier a)))
  | parameter (a : Fin D.parameterCount)

/-- Scalar coordinates of typed polynomial terms, translated terms, and words.
The finite coordinate arities make every primitive and edge application typed. -/
inductive CoordinateTerm (D : DiagramSignature) (k : Type u) (q : ℕ) where
  | variable (i : Fin q)
  | scalar (a : k)
  | parameter (a : Fin D.parameterCount)
  | add (a b : CoordinateTerm D k q)
  | mul (a b : CoordinateTerm D k q)
  | primitive (f : Fin D.primitiveCount)
      (args : D.InputCoordinate f → CoordinateTerm D k q)
      (j : Fin (D.rank (D.output f)))
  | edge (e : Fin D.edgeCount)
      (args : Fin (D.rank (D.source e)) → CoordinateTerm D k q)
      (j : Fin (D.rank (D.target e)))
  | frame (a : Fin D.fixedCount)
      (args : Fin (D.rank (D.fixedCarrier a)) → CoordinateTerm D k q)
      (j : Fin (D.rank (D.fixedCarrier a)))
  | frameInverse (a : Fin D.fixedCount)
      (args : Fin (D.rank (D.fixedCarrier a)) → CoordinateTerm D k q)
      (j : Fin (D.rank (D.fixedCarrier a)))

end DiagramSignature

variable (D : DiagramSignature) (k R : Type u) [CommRing k] [CommRing R]

/-- The finite written equations include Laws, translated preservation,
path relations, fixed declarations, and fixed-diagram equations. -/
structure Presentation where
  equationCount : ℕ
  variableCount : Fin equationCount → ℕ
  left : (a : Fin equationCount) → D.CoordinateTerm k (variableCount a)
  right : (a : Fin equationCount) → D.CoordinateTerm k (variableCount a)
  additionalCount : ℕ
  additional : Fin additionalCount → MvPolynomial D.Slot k
  unitCount : ℕ
  unitPolynomial : Fin unitCount → MvPolynomial D.Slot k
  /-- Rows defining the coefficient-prescribed ambient records.
  They are indexed as a subfamily of these same structural equations. -/
  ambientRow : Fin equationCount → Prop := fun _ => False

/-- Independent natural operations, linear edges, fixed trivializations and parameters.
Only data occur here; the equations are imposed by `SemanticAdmissible`. -/
@[ext]
structure SemanticData where
  primitive : (f : Fin D.primitiveCount) →
    NaturalPolynomialMap R (D.InputCoordinate f) (Fin (D.rank (D.output f)))
  edge : (e : Fin D.edgeCount) → NaturalLinearMap R
    (D.rank (D.source e)) (D.rank (D.target e))
  frame : (a : Fin D.fixedCount) → NaturalLinearMap R
    (D.rank (D.fixedCarrier a)) (D.rank (D.fixedCarrier a))
  frameInverse : (a : Fin D.fixedCount) → NaturalLinearMap R
    (D.rank (D.fixedCarrier a)) (D.rank (D.fixedCarrier a))
  parameter : Fin D.parameterCount → R

/-- Syntax consists of ordinary polynomial normal forms and all matrix entries.
The degree and equation conditions are imposed separately. -/
@[ext]
structure SyntaxData where
  primitive : (f : Fin D.primitiveCount) → Fin (D.rank (D.output f)) →
    MvPolynomial (D.InputCoordinate f) R
  edge : (e : Fin D.edgeCount) → Matrix
    (Fin (D.rank (D.target e))) (Fin (D.rank (D.source e))) R
  frame : (a : Fin D.fixedCount) → Matrix
    (Fin (D.rank (D.fixedCarrier a))) (Fin (D.rank (D.fixedCarrier a))) R
  frameInverse : (a : Fin D.fixedCount) → Matrix
    (Fin (D.rank (D.fixedCarrier a))) (Fin (D.rank (D.fixedCarrier a))) R
  parameter : Fin D.parameterCount → R

variable {D k R}

namespace SemanticData

/-- Definition 8.5 reads coefficients at the universal tuple, directly through
Part 2's natural scalar-operation API. -/
def coefficients (A : SemanticData D R) : SyntaxData D R where
  primitive f j := NaturalScalarOperation.coefficients (A.primitive f j)
  edge e := (A.edge e).matrix
  frame a := (A.frame a).matrix
  frameInverse a := (A.frameInverse a).matrix
  parameter := A.parameter

/-- Evaluate a coordinate term in an arbitrary algebra, independently of syntax. -/
def eval (A : SemanticData D R) {S : Type u} [CommRing S] [Algebra R S]
    (c : k →+* R) {q : ℕ} (x : Fin q → S) : D.CoordinateTerm k q → S
  | .variable i => x i
  | .scalar a => algebraMap R S (c a)
  | .parameter a => algebraMap R S (A.parameter a)
  | .add a b => A.eval c x a + A.eval c x b
  | .mul a b => A.eval c x a * A.eval c x b
  | .primitive f args j => (A.primitive f j).run (fun i => A.eval c x (args i))
  | .edge e args j => (A.edge e).run (fun i => A.eval c x (args i)) j
  | .frame a args j => (A.frame a).run (fun i => A.eval c x (args i)) j
  | .frameInverse a args j => (A.frameInverse a).run (fun i => A.eval c x (args i)) j

end SemanticData

namespace SyntaxData

/-- Evaluate the normalized candidate. No choice of a syntax witness is made. -/
def evaluate (A : SyntaxData D R) : SemanticData D R where
  primitive f j := NaturalScalarOperation.evaluate (A.primitive f j)
  edge e := NaturalLinearMap.ofMatrix (A.edge e)
  frame a := NaturalLinearMap.ofMatrix (A.frame a)
  frameInverse a := NaturalLinearMap.ofMatrix (A.frameInverse a)
  parameter := A.parameter

/-- Read a coordinate variable for the additional polynomial conditions. -/
def slot (A : SyntaxData D R) : D.Slot → R
  | .coefficient f j ν => MvPolynomial.coeff ν.val (A.primitive f j)
  | .edge e i j => A.edge e i j
  | .frame a i j => A.frame a i j
  | .frameInverse a i j => A.frameInverse a i j
  | .parameter a => A.parameter a

/-- Expand the actual written term by polynomial substitution and matrix multiplication. -/
def expand (A : SyntaxData D R) (c : k →+* R) {q : ℕ} :
    D.CoordinateTerm k q → MvPolynomial (Fin q) R
  | .variable i => X i
  | .scalar a => C (c a)
  | .parameter a => C (A.parameter a)
  | .add a b => A.expand c a + A.expand c b
  | .mul a b => A.expand c a * A.expand c b
  | .primitive f args j => MvPolynomial.aeval (fun i => A.expand c (args i)) (A.primitive f j)
  | .edge e args j => ∑ i, C (A.edge e j i) * A.expand c (args i)
  | .frame a args j => ∑ i, C (A.frame a j i) * A.expand c (args i)
  | .frameInverse a args j => ∑ i, C (A.frameInverse a j i) * A.expand c (args i)

/-- The total-degree convention immediately above Definition 8.5 includes zero. -/
def DegreeBounded (A : SyntaxData D R) : Prop :=
  ∀ f j ν, D.degree f < ν.sum (fun _ n => n) →
    MvPolynomial.coeff ν (A.primitive f j) = 0

end SyntaxData

/-- Independent semantic conditions of Definition 8.5. All written equations
hold on every algebra and every input, rather than only on ground-ring points. -/
def SemanticAdmissible (P : Presentation D k) (c : k →+* R) (A : SemanticData D R) : Prop :=
  A.coefficients.DegreeBounded ∧
  (∀ (S : Type u) [CommRing S] [Algebra R S] a (x : Fin (P.variableCount a) → S),
    A.eval c x (P.left a) = A.eval c x (P.right a)) ∧
  (∀ (S : Type u) [CommRing S] [Algebra R S] a (x : Fin (D.rank (D.fixedCarrier a)) → S),
    (A.frame a).run ((A.frameInverse a).run x) = x ∧
    (A.frameInverse a).run ((A.frame a).run x) = x) ∧
  (∀ a, MvPolynomial.eval₂ c A.coefficients.slot (P.additional a) = 0) ∧
  (∀ a, IsUnit (MvPolynomial.eval₂ c A.coefficients.slot (P.unitPolynomial a)))

/-- The coefficient and inverse-variable equations of Definition 8.5.
No semantic surjectivity condition is included in this predicate. -/
def SyntaxAdmissible (P : Presentation D k) (c : k →+* R)
    (A : SyntaxData D R) (inverse : Fin P.unitCount → R) : Prop :=
  A.DegreeBounded ∧
  (∀ a ν, MvPolynomial.coeff ν
    (A.expand c (P.left a) - A.expand c (P.right a)) = 0) ∧
  (∀ a, A.frame a * A.frameInverse a = 1 ∧ A.frameInverse a * A.frame a = 1) ∧
  (∀ a, MvPolynomial.eval₂ c A.slot (P.additional a) = 0) ∧
  (∀ a, inverse a * MvPolynomial.eval₂ c A.slot (P.unitPolynomial a) = 1)

/-- Independent admissible semantic objects of Definition 8.5. -/
abbrev SemanticObject (P : Presentation D k) (c : k →+* R) :=
  {A : SemanticData D R // SemanticAdmissible P c A}

/-- Normal-form candidates keep inverse variables explicitly, with no arbitrary witness. -/
structure SyntaxObject (P : Presentation D k) (c : k →+* R) where
  data : SyntaxData D R
  inverse : Fin P.unitCount → R
  admissible : SyntaxAdmissible P c data inverse

/-- Inverse variables in a commutative ring are unique, including in the zero ring. -/
theorem unitInverse_unique {g t t' : R} (h : t * g = 1) (h' : t' * g = 1) : t = t' := by
  calc
    t = t * (t' * g) := by rw [h', mul_one]
    _ = t' * (t * g) := mul_left_comm _ _ _
    _ = t' := by rw [h, mul_one]

/-- Candidate inverse variables add no choice to a fixed coefficient record. -/
theorem SyntaxObject.inverse_eq_of_data_eq (P : Presentation D k) (c : k →+* R)
    (A B : SyntaxObject P c) (h : A.data = B.data) : A.inverse = B.inverse := by
  funext i
  apply unitInverse_unique (g := MvPolynomial.eval₂ c B.data.slot (P.unitPolynomial i))
  · simpa only [← h] using A.admissible.2.2.2.2 i
  · exact B.admissible.2.2.2.2 i

/-- Basic extensionality for normal candidates includes uniqueness of all inverse variables. -/
@[ext]
theorem SyntaxObject.ext_data (P : Presentation D k) (c : k →+* R)
    (A B : SyntaxObject P c) (h : A.data = B.data) : A = B := by
  have hi := A.inverse_eq_of_data_eq P c B h
  cases A
  cases B
  cases h
  cases hi
  rfl

/-- Evaluating the polynomial expansion of a coordinate term gives its value
in the natural operation model over every coefficient algebra. -/
theorem expand_eval (c : k →+* R) (A : SyntaxData D R)
    {S : Type u} [CommRing S] [Algebra R S] {q : ℕ}
    (t : D.CoordinateTerm k q) (x : Fin q → S) :
    MvPolynomial.aeval x (A.expand c t) = A.evaluate.eval c x t := by
  induction t with
  | «variable» i => exact MvPolynomial.aeval_X _ _
  | scalar a => exact MvPolynomial.aeval_C _ _
  | «parameter» a => exact MvPolynomial.aeval_C _ _
  | add a b ha hb => simp only [SyntaxData.expand, SemanticData.eval, map_add, ha, hb]
  | mul a b ha hb => simp only [SyntaxData.expand, SemanticData.eval, map_mul, ha, hb]
  | primitive f args j ih =>
    simp only [SyntaxData.expand, SemanticData.eval, SyntaxData.evaluate,
      NaturalScalarOperation.evaluate, MvPolynomial.comp_aeval_apply, ih]
  | edge e args j ih =>
    simp only [SyntaxData.expand, SemanticData.eval, SyntaxData.evaluate, NaturalLinearMap.ofMatrix,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
      MvPolynomial.aeval_C, ih]
  | frame a args j ih =>
    simp only [SyntaxData.expand, SemanticData.eval, SyntaxData.evaluate, NaturalLinearMap.ofMatrix,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
      MvPolynomial.aeval_C, ih]
  | frameInverse a args j ih =>
    simp only [SyntaxData.expand, SemanticData.eval, SyntaxData.evaluate, NaturalLinearMap.ofMatrix,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
      MvPolynomial.aeval_C, ih]

/-- Evaluation followed by extraction retains every coefficient and matrix. -/
theorem coefficients_evaluate (A : SyntaxData D R) : A.evaluate.coefficients = A := by
  apply SyntaxData.ext
  · funext f j
    exact MvPolynomial.aeval_X_left_apply _
  · funext e; exact NaturalLinearMap.matrixEquiv.right_inv _
  · funext a; exact NaturalLinearMap.matrixEquiv.right_inv _
  · funext a; exact NaturalLinearMap.matrixEquiv.right_inv _
  · rfl

/-- Extraction determines all independent natural operations on every test algebra. -/
theorem evaluate_coefficients (A : SemanticData D R) : A.coefficients.evaluate = A := by
  apply SemanticData.ext
  · funext f; exact NaturalPolynomialMap.evaluate_coefficients (A.primitive f)
  · funext e; exact NaturalLinearMap.matrixEquiv.left_inv _
  · funext a; exact NaturalLinearMap.matrixEquiv.left_inv _
  · funext a; exact NaturalLinearMap.matrixEquiv.left_inv _
  · rfl

/-- Evaluation of a coefficient matrix after scalar extension. -/
private abbrev act {m n : ℕ} {S : Type u} [CommRing S] [Algebra R S]
    (M : Matrix (Fin n) (Fin m) R) (x : Fin m → S) :=
  (M.map (algebraMap R S)).mulVec x

/-- Scalar extension carries matrix products to composition on vectors. -/
private theorem act_mul {l m n : ℕ} {S : Type u} [CommRing S] [Algebra R S]
    (M : Matrix (Fin n) (Fin m) R) (N : Matrix (Fin m) (Fin l) R) (x : Fin l → S) :
    act (M * N) x = act M (act N x) := by
  simp only [act, Matrix.map_mul, Matrix.mulVec_mulVec]

/-- The identity matrix acts identically over any algebra. -/
private theorem act_one {n : ℕ} {S : Type u} [CommRing S] [Algebra R S] (x : Fin n → S) :
    act (1 : Matrix (Fin n) (Fin n) R) x = x := by
  simp only [act, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

/-- Ground-ring basis vectors detect equal matrices. -/
private theorem act_ext {m n : ℕ} {M N : Matrix (Fin n) (Fin m) R}
    (h : ∀ x : Fin m → R, act M x = act N x) : M = N := by
  funext i j
  simpa only [act, Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i

/-- Soundness of coefficient equations, including both inverse relations. -/
private theorem sound (P : Presentation D k) (c : k →+* R) (A : SyntaxObject P c) :
    SemanticAdmissible P c A.data.evaluate := by
  obtain ⟨hd, he, hi, ha, hu⟩ := A.admissible
  refine ⟨by simpa only [coefficients_evaluate] using hd, ?_, ?_, ?_, ?_⟩
  · intro S _ _ a x
    rw [← expand_eval c A.data, ← expand_eval c A.data]
    apply congrArg (MvPolynomial.aeval x)
    apply sub_eq_zero.mp
    exact MvPolynomial.ext _ _ (fun ν => by simpa only [MvPolynomial.coeff_zero] using he a ν)
  · intro S _ _ a x
    change act _ (act _ x) = x ∧ act _ (act _ x) = x
    simp only [← act_mul, (hi a).1, (hi a).2, act_one, and_self]
  · simpa only [coefficients_evaluate] using ha
  · intro a
    rw [coefficients_evaluate]
    exact isUnit_iff_exists_inv'.mpr ⟨_, hu a⟩

/-- Reconstruct a normal candidate by coefficient extraction and unit inversion. -/
def extractObject (P : Presentation D k) (c : k →+* R) (A : SemanticObject P c) :
    SyntaxObject P c where
  data := A.val.coefficients
  inverse a := ↑((A.property.2.2.2.2 a).unit⁻¹)
  admissible := by
    obtain ⟨hd, he, hi, ha, hu⟩ := A.property
    refine ⟨hd, ?_, ?_, ha, ?_⟩
    · intro a ν
      have eqn := he (MvPolynomial (Fin (P.variableCount a)) R) a MvPolynomial.X
      rw [← evaluate_coefficients A.val] at eqn
      rw [← expand_eval c A.val.coefficients, ← expand_eval c A.val.coefficients,
        MvPolynomial.aeval_X_left_apply,
        MvPolynomial.aeval_X_left_apply] at eqn
      simp only [eqn, sub_self, MvPolynomial.coeff_zero]
    · intro a
      constructor
      · apply act_ext
        intro x
        rw [act_mul, act_one]
        simpa only [act, SemanticData.coefficients, NaturalLinearMap.run_eq_mulVec] using (hi R a x).1
      · apply act_ext
        intro x
        rw [act_mul, act_one]
        simpa only [act, SemanticData.coefficients, NaturalLinearMap.run_eq_mulVec] using (hi R a x).2
    · intro a
      exact (hu a).unit.inv_val

/-- Theorem 8.6, object-level coefficient extraction and evaluation.
Its assumptions are precisely the fixed finite presentation of Definition 8.5. -/
theorem exists_candidate_equivalence (P : Presentation D k) (c : k →+* R) :
    ∃ e : SyntaxObject P c ≃ SemanticObject P c,
      ∀ A, (e A).val = A.data.evaluate := by
  refine ⟨⟨(fun A => ⟨A.data.evaluate, sound P c A⟩), extractObject P c, ?_, ?_⟩, fun _ => rfl⟩
  · intro A
    apply SyntaxObject.ext_data P c
    exact coefficients_evaluate A.data
  · intro A
    exact Subtype.ext (evaluate_coefficients A.val)

/-- Every comparison on the independent semantic side is a family of natural
linear equivalences, retaining all primitive, edge, and fixed-frame squares. -/
@[ext]
structure SemanticComparison (A B : SemanticData D R) where
  onCarrier {S : Type u} [CommRing S] [Algebra R S] (s : Fin D.carrierCount) :
    (Fin (D.rank s) → S) ≃ₗ[S] (Fin (D.rank s) → S)
  natural {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (s : Fin D.carrierCount) (x : Fin (D.rank s) → S) :
    (fun i => f (onCarrier s x i)) = onCarrier s (fun i => f (x i))
  primitive {S : Type u} [CommRing S] [Algebra R S] (f : Fin D.primitiveCount)
    (x : D.InputCoordinate f → S) :
    onCarrier (D.output f) (fun j => (A.primitive f j).run x) =
      fun j => (B.primitive f j).run
        (fun i => onCarrier (D.input f i.1) (fun z => x ⟨i.1, z⟩) i.2)
  edge {S : Type u} [CommRing S] [Algebra R S] (e : Fin D.edgeCount)
    (x : Fin (D.rank (D.source e)) → S) :
    onCarrier (D.target e) ((A.edge e).run x) =
      (B.edge e).run (onCarrier (D.source e) x)
  frame {S : Type u} [CommRing S] [Algebra R S] (a : Fin D.fixedCount)
    (x : Fin (D.rank (D.fixedCarrier a)) → S) :
    (B.frame a).run (onCarrier (D.fixedCarrier a) x) = (A.frame a).run x
  fixedSort {S : Type u} [CommRing S] [Algebra R S] (s : Fin D.carrierCount) :
    D.fixedSort s → onCarrier (S := S) s = LinearEquiv.refl S _
  parameter : A.parameter = B.parameter

/-- Multiplication of a coefficient matrix and polynomial inputs. -/
def matrixPolynomial {m n : ℕ} (M : Matrix (Fin n) (Fin m) R)
    {I : Type v} (x : Fin m → MvPolynomial I R) : Fin n → MvPolynomial I R :=
  fun i => ∑ j, C (M i j) * x j

/-- All candidate comparisons are invertible matrices, rather than a selected
subfamily of elementary basis changes. -/
@[ext]
structure SyntaxComparison (A B : SyntaxData D R) where
  matrix (s : Fin D.carrierCount) : Matrix (Fin (D.rank s)) (Fin (D.rank s)) R
  inverse (s : Fin D.carrierCount) : Matrix (Fin (D.rank s)) (Fin (D.rank s)) R
  inverse_left (s) : inverse s * matrix s = 1
  inverse_right (s) : matrix s * inverse s = 1
  primitive (f : Fin D.primitiveCount) :
    matrixPolynomial (matrix (D.output f)) (A.primitive f) =
      fun j => MvPolynomial.aeval
        (fun i : D.InputCoordinate f =>
          matrixPolynomial (matrix (D.input f i.1))
            (fun z => X (⟨i.1, z⟩ : D.InputCoordinate f)) i.2)
        (B.primitive f j)
  edge (e : Fin D.edgeCount) :
    matrix (D.target e) * A.edge e = B.edge e * matrix (D.source e)
  frame (a : Fin D.fixedCount) : B.frame a * matrix (D.fixedCarrier a) = A.frame a
  fixedSort (s : Fin D.carrierCount) : D.fixedSort s → matrix s = 1
  parameter : A.parameter = B.parameter

namespace SemanticComparison

/-- Identity comparison, retaining the fixed identifications. -/
def refl (A : SemanticData D R) : SemanticComparison A A where
  onCarrier s := LinearEquiv.refl _ _
  natural := by intros; rfl
  primitive := by intros; rfl
  edge := by intros; rfl
  frame := by intros; rfl
  fixedSort := by intros; rfl
  parameter := rfl

/-- Composition includes all carriers and all natural comparison squares. -/
def trans {A B C : SemanticData D R} (f : SemanticComparison A B)
    (g : SemanticComparison B C) : SemanticComparison A C where
  onCarrier s := (f.onCarrier s).trans (g.onCarrier s)
  natural := by
    intro S T _ _ _ _ h s x
    exact (g.natural h s _).trans (congrArg (g.onCarrier s) (f.natural h s x))
  primitive := by
    intro S _ _ h x
    change g.onCarrier _ (f.onCarrier _ _) = _
    rw [f.primitive, g.primitive]
    rfl
  edge := by
    intro S _ _ e x
    change g.onCarrier _ (f.onCarrier _ _) = _
    rw [f.edge, g.edge]
    rfl
  frame := by
    intro S _ _ a x
    change (C.frame a).run (g.onCarrier _ (f.onCarrier _ x)) = _
    rw [g.frame, f.frame]
  fixedSort := by
    intro S _ _ s hs
    rw [f.fixedSort s hs, g.fixedSort s hs]
    rfl
  parameter := f.parameter.trans g.parameter

/-- Inversion is pointwise inversion of the natural linear equivalences. -/
def symm {A B : SemanticData D R} (f : SemanticComparison A B) : SemanticComparison B A where
  onCarrier s := (f.onCarrier s).symm
  natural := by
    intro S T _ _ _ _ h s x
    apply (f.onCarrier s).injective
    rw [LinearEquiv.apply_symm_apply, ← f.natural, LinearEquiv.apply_symm_apply]
  primitive := by
    intro S _ _ h x
    apply (f.onCarrier _).injective
    rw [LinearEquiv.apply_symm_apply, f.primitive]
    simp only [LinearEquiv.apply_symm_apply]
  edge := by
    intro S _ _ e x
    apply (f.onCarrier _).injective
    rw [LinearEquiv.apply_symm_apply, f.edge, LinearEquiv.apply_symm_apply]
  frame := by
    intro S _ _ a x
    rw [← f.frame, LinearEquiv.apply_symm_apply]
  fixedSort := by
    intro S _ _ s hs
    rw [f.fixedSort s hs]
    rfl
  parameter := f.parameter.symm

end SemanticComparison

/-- Act on each position in the input tuple using its designated carrier matrix. -/
private def inputAct (f : Fin D.primitiveCount)
    (M : (s : Fin D.carrierCount) → Matrix (Fin (D.rank s)) (Fin (D.rank s)) R)
    {S : Type u} [CommRing S] [Algebra R S] (x : D.InputCoordinate f → S) :
    D.InputCoordinate f → S :=
  fun i => act (M (D.input f i.1)) (fun z => x ⟨i.1, z⟩) i.2

/-- Polynomial preservation can be tested on arbitrary tuples or at the universal tuple. -/
private theorem primitive_iff {A B : SyntaxData D R}
    (M : (s : Fin D.carrierCount) → Matrix (Fin (D.rank s)) (Fin (D.rank s)) R)
    (f : Fin D.primitiveCount) :
    (matrixPolynomial (M (D.output f)) (A.primitive f) =
      fun j => MvPolynomial.aeval (fun i : D.InputCoordinate f =>
        matrixPolynomial (M (D.input f i.1))
          (fun z => X (⟨i.1, z⟩ : D.InputCoordinate f)) i.2) (B.primitive f j)) ↔
    ∀ (S : Type u) [CommRing S] [Algebra R S] (x : D.InputCoordinate f → S),
      act (M (D.output f)) (fun j => MvPolynomial.aeval x (A.primitive f j)) =
        fun j => MvPolynomial.aeval (inputAct f M x) (B.primitive f j) := by
  constructor
  · intro h S _ _ x
    funext j
    have eqn := congrArg (MvPolynomial.aeval x) (congrFun h j)
    simpa only [matrixPolynomial, inputAct, act, Matrix.mulVec, dotProduct,
      Matrix.map_apply, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.comp_aeval_apply, MvPolynomial.algebraMap_eq] using eqn
  · intro h
    simpa only [MvPolynomial.aeval_X_left_apply] using
      h (MvPolynomial (D.InputCoordinate f) R) MvPolynomial.X

/-- Successive input changes compose at every input position, including repeated sorts. -/
private theorem inputAct_mul (f : Fin D.primitiveCount)
    (M N : (s : Fin D.carrierCount) → Matrix (Fin (D.rank s)) (Fin (D.rank s)) R)
    {S : Type u} [CommRing S] [Algebra R S] (x : D.InputCoordinate f → S) :
    inputAct f (fun s => M s * N s) x = inputAct f M (inputAct f N x) := by
  funext i
  exact congrFun (act_mul _ _ _) i.2

/-- Identity matrices act identically on typed input tuples. -/
private theorem inputAct_one (f : Fin D.primitiveCount)
    {S : Type u} [CommRing S] [Algebra R S] (x : D.InputCoordinate f → S) :
    inputAct f (R := R) (fun _ => 1) x = x := by
  funext i
  exact congrFun (act_one (R := R) _) i.2

namespace SyntaxComparison

/-- Identity matrices give the syntactic identity comparison. -/
def refl (A : SyntaxData D R) : SyntaxComparison A A where
  matrix _ := 1
  inverse _ := 1
  inverse_left := by intros; simp only [one_mul]
  inverse_right := by intros; simp only [one_mul]
  primitive := by
    intro f
    apply (primitive_iff (A := A) (B := A) (fun _ => 1) f).mpr
    intro S _ _ x
    rw [act_one, inputAct_one]
  edge := by intro e; simp only [Matrix.one_mul, Matrix.mul_one]
  frame := by intros; simp only [mul_one]
  fixedSort := by intros; rfl
  parameter := rfl

/-- Comparison composition uses the actual matrix product. -/
def trans {A B C : SyntaxData D R} (f : SyntaxComparison A B)
    (g : SyntaxComparison B C) : SyntaxComparison A C where
  matrix s := g.matrix s * f.matrix s
  inverse s := f.inverse s * g.inverse s
  inverse_left := by
    intro s
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g.inverse s), g.inverse_left, Matrix.one_mul, f.inverse_left]
  inverse_right := by
    intro s
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (f.matrix s), f.inverse_right, Matrix.one_mul, g.inverse_right]
  primitive := by
    intro h
    apply (primitive_iff (A := A) (B := C) (fun s => g.matrix s * f.matrix s) h).mpr
    intro S _ _ x
    rw [act_mul, inputAct_mul, (primitive_iff (A := A) (B := B) f.matrix h).mp (f.primitive h) S x,
      (primitive_iff (A := B) (B := C) g.matrix h).mp (g.primitive h) S]
  edge := by
    intro e
    rw [Matrix.mul_assoc, f.edge, ← Matrix.mul_assoc, g.edge, Matrix.mul_assoc]
  frame := by
    intro a
    rw [← Matrix.mul_assoc, g.frame, f.frame]
  fixedSort := by
    intro s h
    rw [f.fixedSort s h, g.fixedSort s h, Matrix.one_mul]
  parameter := f.parameter.trans g.parameter

/-- Inverse comparison exchanges the matrix and its uniquely determined inverse. -/
def symm {A B : SyntaxData D R} (f : SyntaxComparison A B) : SyntaxComparison B A where
  matrix := f.inverse
  inverse := f.matrix
  inverse_left := f.inverse_right
  inverse_right := f.inverse_left
  primitive := by
    intro h
    apply (primitive_iff (A := B) (B := A) f.inverse h).mpr
    intro S _ _ x
    have eqn := (primitive_iff (A := A) (B := B) f.matrix h).mp (f.primitive h) S
      (inputAct h f.inverse x)
    rw [← inputAct_mul, show (fun s => f.matrix s * f.inverse s) = (fun _ => 1) from
      funext f.inverse_right, inputAct_one] at eqn
    rw [← eqn, ← act_mul, f.inverse_left, act_one]
  edge := by
    intro e
    calc
      f.inverse (D.target e) * B.edge e =
          f.inverse (D.target e) * ((B.edge e * f.matrix (D.source e)) * f.inverse (D.source e)) := by
            rw [Matrix.mul_assoc (B.edge e), f.inverse_right, Matrix.mul_one]
      _ = A.edge e * f.inverse (D.source e) := by
        rw [← f.edge, ← Matrix.mul_assoc (f.inverse (D.target e)), ← Matrix.mul_assoc,
          f.inverse_left, Matrix.one_mul]
  frame := by
    intro a
    rw [← f.frame, Matrix.mul_assoc, f.inverse_right, Matrix.mul_one]
  fixedSort := by
    intro s h
    simpa only [f.fixedSort s h, Matrix.mul_one] using f.inverse_left s
  parameter := f.parameter.symm

/-- Matrix comparisons evaluate to all corresponding natural linear isomorphisms. -/
def evaluate {A B : SyntaxData D R} (f : SyntaxComparison A B) :
    SemanticComparison A.evaluate B.evaluate where
  onCarrier {S} _ _ s :=
    { toLinearMap := (NaturalLinearMap.ofMatrix (f.matrix s)).run
      invFun := (NaturalLinearMap.ofMatrix (f.inverse s)).run
      left_inv := by
        intro x
        change act _ (act _ x) = x
        rw [← act_mul, f.inverse_left, act_one]
      right_inv := by
        intro x
        change act _ (act _ x) = x
        rw [← act_mul, f.inverse_right, act_one] }
  natural := by
    intro S T _ _ _ _ h s x
    exact (NaturalLinearMap.ofMatrix (f.matrix s)).natural h x
  primitive := by
    intro S _ _ h x
    exact (primitive_iff (A := A) (B := B) f.matrix h).mp (f.primitive h) S x
  edge := by
    intro S _ _ e x
    change act _ (act _ x) = act _ (act _ x)
    rw [← act_mul, f.edge, act_mul]
  frame := by
    intro S _ _ a x
    change act _ (act _ x) = act _ x
    rw [← act_mul, f.frame]
  fixedSort := by
    intro S _ _ s hs
    apply LinearEquiv.ext
    intro x
    change act (f.matrix s) x = x
    rw [f.fixedSort s hs, act_one]
  parameter := f.parameter

end SyntaxComparison

/-- Definition 8.5 uses the full groupoid of semantic comparisons. -/
instance semanticGroupoid (P : Presentation D k) (c : k →+* R) :
    Groupoid (SemanticObject P c) where
  Hom A B := SemanticComparison A.val B.val
  id A := SemanticComparison.refl A.val
  comp f g := f.trans g
  id_comp := by
    intros; apply SemanticComparison.ext; rfl
  comp_id := by
    intros; apply SemanticComparison.ext; rfl
  assoc := by
    intros; apply SemanticComparison.ext; rfl
  inv f := f.symm
  inv_comp := by
    intros; apply SemanticComparison.ext; funext S _ _ s; apply LinearEquiv.ext; exact (fun x => LinearEquiv.apply_symm_apply _ x)
  comp_inv := by
    intros; apply SemanticComparison.ext; funext S _ _ s; apply LinearEquiv.ext; exact (fun x => LinearEquiv.symm_apply_apply _ x)

/-- Definition 8.5 uses the full groupoid of invertible matrix comparisons. -/
instance syntaxGroupoid (P : Presentation D k) (c : k →+* R) :
    Groupoid (SyntaxObject P c) where
  Hom A B := SyntaxComparison A.data B.data
  id A := SyntaxComparison.refl A.data
  comp f g := f.trans g
  id_comp := by
    intros; apply SyntaxComparison.ext <;> funext s <;> simp [SyntaxComparison.trans, SyntaxComparison.refl]
  comp_id := by
    intros; apply SyntaxComparison.ext <;> funext s <;> simp [SyntaxComparison.trans, SyntaxComparison.refl]
  assoc := by
    intros; apply SyntaxComparison.ext <;> funext s <;> simp [SyntaxComparison.trans, Matrix.mul_assoc]
  inv f := f.symm
  inv_comp := by
    intros; apply SyntaxComparison.ext <;> funext s <;> simp [SyntaxComparison.trans, SyntaxComparison.refl, SyntaxComparison.symm, SyntaxComparison.inverse_right]
  comp_inv := by
    intros; apply SyntaxComparison.ext <;> funext s <;> simp [SyntaxComparison.trans, SyntaxComparison.refl, SyntaxComparison.symm, SyntaxComparison.inverse_left]

/-- Theorem 8.6: soundness is proved from the actual coefficient equations. -/
theorem evaluate_admissible (P : Presentation D k) (c : k →+* R)
    (A : SyntaxObject P c) : SemanticAdmissible P c A.data.evaluate := sound P c A

/-- The evaluation functor of Theorem 8.6 has actual evaluation on objects
and invertible coefficient matrices on every comparison. -/
def evaluation (P : Presentation D k) (c : k →+* R) :
    SyntaxObject P c ⥤ SemanticObject P c where
  obj A := ⟨A.data.evaluate, evaluate_admissible P c A⟩
  map f := f.evaluate
  map_id := by
    intro A
    apply SemanticComparison.ext
    funext S _ _ s
    apply LinearEquiv.ext
    exact act_one
  map_comp := by
    intro A B C f g
    apply SemanticComparison.ext
    funext S _ _ s
    apply LinearEquiv.ext
    exact act_mul _ _

/-- Forget only invertibility of a natural linear comparison at a given carrier. -/
private def carrierMap {A B : SemanticData D R} (f : SemanticComparison A B)
    (s : Fin D.carrierCount) : NaturalLinearMap R (D.rank s) (D.rank s) where
  run := (f.onCarrier s).toLinearMap
  natural g x := f.natural g s x

/-- Extraction at basis vectors computes the action on every test algebra. -/
private theorem act_carrier {A B : SemanticData D R} (f : SemanticComparison A B)
    (s : Fin D.carrierCount) {S : Type u} [CommRing S] [Algebra R S]
    (x : Fin (D.rank s) → S) : act (carrierMap f s).matrix x = f.onCarrier s x :=
  ((carrierMap f s).run_eq_mulVec x).symm

/-- Extract all comparison matrices and their inverses using independent naturality. -/
def extractComparison {A B : SyntaxData D R}
    (f : SemanticComparison A.evaluate B.evaluate) : SyntaxComparison A B where
  matrix s := (carrierMap f s).matrix
  inverse s := (carrierMap f.symm s).matrix
  inverse_left := by
    intro s
    apply act_ext
    intro x
    rw [act_mul, act_carrier, act_carrier, act_one]
    exact LinearEquiv.symm_apply_apply _ _
  inverse_right := by
    intro s
    apply act_ext
    intro x
    rw [act_mul, act_carrier, act_carrier, act_one]
    exact LinearEquiv.apply_symm_apply _ _
  primitive := by
    intro h
    apply (primitive_iff (A := A) (B := B) (fun s => (carrierMap f s).matrix) h).mpr
    intro S _ _ x
    have inputs : inputAct h (fun s => (carrierMap f s).matrix) x =
        fun i => f.onCarrier (D.input h i.1) (fun z => x ⟨i.1, z⟩) i.2 := by
      funext i
      exact congrFun (act_carrier f (D.input h i.1) (fun z => x ⟨i.1, z⟩)) i.2
    rw [act_carrier, inputs]
    exact f.primitive h x
  edge := by
    intro e
    apply act_ext
    intro x
    simp only [act_mul, act_carrier]
    exact f.edge e x
  frame := by
    intro a
    apply act_ext
    intro x
    rw [act_mul, act_carrier]
    exact f.frame a x
  fixedSort := by
    intro s hs
    apply act_ext
    intro x
    rw [act_carrier, f.fixedSort s hs, act_one]
    rfl
  parameter := f.parameter

/-- Theorem 8.6 recovers all natural comparison isomorphisms, with no selected
matrix generators and no flatness hypothesis. -/
theorem evaluation_hom_bijective (P : Presentation D k) (c : k →+* R)
    (A B : SyntaxObject P c) : Function.Bijective
      (fun f : A ⟶ B => (evaluation P c).map f) := by
  constructor
  · intro f g h
    change f.evaluate = g.evaluate at h
    have hm : f.matrix = g.matrix := by
      funext s
      exact (NaturalLinearMap.matrixEquiv.right_inv (f.matrix s)).symm.trans
        ((congrArg (fun a => (carrierMap a s).matrix) h).trans
          (NaturalLinearMap.matrixEquiv.right_inv (g.matrix s)))
    apply SyntaxComparison.ext hm
    funext s
    calc
      _ = f.inverse s * (g.matrix s * g.inverse s) := by rw [g.inverse_right, Matrix.mul_one]
      _ = _ := by rw [← hm, ← Matrix.mul_assoc, f.inverse_left, Matrix.one_mul]
  · intro g
    refine ⟨extractComparison g, ?_⟩
    apply SemanticComparison.ext
    funext S _ _ s
    apply LinearEquiv.ext
    exact act_carrier g s

/-- Theorem 8.6, the complete groupoid equivalence for every coefficient algebra. -/
theorem evaluation_isEquivalence (P : Presentation D k) (c : k →+* R) :
    (evaluation P c).IsEquivalence := by
  let F := evaluation P c
  letI : F.Faithful := ⟨fun {_ _ _ _} h => (evaluation_hom_bijective P c _ _).1 h⟩
  letI : F.Full := ⟨(evaluation_hom_bijective P c _ _).2⟩
  letI : F.EssSurj := ⟨fun A => ⟨extractObject P c A,
    ⟨eqToIso (Subtype.ext (evaluate_coefficients A.val))⟩⟩⟩
  exact {}


/-- Restriction of a natural linear operation along an arbitrary coefficient map.
The test module is still linear over its test algebra; no flatness is used. -/
def linearChangeBase {R' : Type u} [CommRing R'] (f : R →+* R')
    {m n : ℕ} (a : NaturalLinearMap R m n) : NaturalLinearMap R' m n where
  run {S} _ _ :=
    letI : Algebra R S := ((algebraMap R' S).comp f).toAlgebra
    a.run
  natural := by
    intro S T _ _ _ _ g x
    letI : Algebra R S := ((algebraMap R' S).comp f).toAlgebra
    letI : Algebra R T := ((algebraMap R' T).comp f).toAlgebra
    exact a.natural (⟨g.toRingHom, fun r => g.commutes (f r)⟩ : S →ₐ[R] T) x

/-- At the new ground ring, the restricted family has the mapped matrix columns. -/
private theorem matrix_restrict {R' : Type u} [CommRing R'] (f : R →+* R')
    {m n : ℕ} (a : NaturalLinearMap R m n) :
    (linearChangeBase f a).matrix = a.matrix.map f := by
  letI : Algebra R R' := ((algebraMap R' R').comp f).toAlgebra
  funext i j
  change a.run (S := R') (Pi.single j 1) i = _
  rw [a.run_eq_mulVec, Matrix.mulVec_single_one]
  rfl

namespace SyntaxData

/-- Arbitrary coefficient change applies the ring map to every coefficient and matrix entry. -/
def map {R' : Type u} [CommRing R'] (f : R →+* R') (A : SyntaxData D R) :
    SyntaxData D R' where
  primitive g j := MvPolynomial.map f (A.primitive g j)
  edge e := (A.edge e).map f
  frame a := (A.frame a).map f
  frameInverse a := (A.frameInverse a).map f
  parameter a := f (A.parameter a)

end SyntaxData

namespace SemanticData

/-- Coefficient change on independent natural data restricts test algebras.
Its construction does not use a generating syntax object. -/
def map {R' : Type u} [CommRing R'] (f : R →+* R') (A : SemanticData D R) :
    SemanticData D R' where
  primitive g j := (A.primitive g j).changeBase f
  edge e := linearChangeBase f (A.edge e)
  frame a := linearChangeBase f (A.frame a)
  frameInverse a := linearChangeBase f (A.frameInverse a)
  parameter a := f (A.parameter a)

end SemanticData

/-- Extraction commutes with every coefficient change, including nonflat maps. -/
theorem coefficients_map {R' : Type u} [CommRing R'] (f : R →+* R')
    (A : SemanticData D R) : (A.map f).coefficients = A.coefficients.map f := by
  apply SyntaxData.ext
  · funext g; exact NaturalPolynomialMap.coefficients_changeBase f (A.primitive g)
  · funext e; exact matrix_restrict _ _
  · funext a; exact matrix_restrict _ _
  · funext a; exact matrix_restrict _ _
  · rfl

/-- Evaluation commutes with arbitrary coefficient change at the level of all data. -/
theorem evaluate_map {R' : Type u} [CommRing R'] (f : R →+* R')
    (A : SyntaxData D R) : (A.map f).evaluate = A.evaluate.map f := by
  rw [← evaluate_coefficients (A.evaluate.map f), coefficients_map, coefficients_evaluate]

/-- Reading a coordinate slot commutes with its coefficient map. -/
private theorem slot_map {R' : Type u} [CommRing R'] (f : R →+* R') (A : SyntaxData D R)
    (i : D.Slot) : (A.map f).slot i = f (A.slot i) := by
  cases i <;> first | rfl | exact MvPolynomial.coeff_map _ _ _

/-- Mapping the coefficients of a substituted polynomial commutes with substitution. -/
private theorem map_substitute {R' : Type u} [CommRing R'] (f : R →+* R')
    {I J : Type} (x : I → MvPolynomial J R) (p : MvPolynomial I R) :
    MvPolynomial.map f (MvPolynomial.aeval x p) =
    MvPolynomial.aeval (fun i => MvPolynomial.map f (x i)) (MvPolynomial.map f p) :=
  MvPolynomial.map_eval₂ f x p

/-- The coefficient map commutes with expansion of the written coordinate term. -/
private theorem expand_map {R' : Type u} [CommRing R'] (f : R →+* R')
    (A : SyntaxData D R) (c : k →+* R) {q : ℕ} (t : D.CoordinateTerm k q) :
    MvPolynomial.map f (A.expand c t) = (A.map f).expand (f.comp c) t := by
  induction t <;> simp only [SyntaxData.expand, SyntaxData.map, MvPolynomial.map_X,
    MvPolynomial.map_C, map_add, map_mul, map_sum, map_substitute, Matrix.map_apply,
    RingHom.comp_apply, *]

/-- Evaluating an additional polynomial commutes with the coefficient map. -/
private theorem evalSlot_map {R' : Type u} [CommRing R'] (f : R →+* R') (A : SyntaxData D R)
    (c : k →+* R) (p : MvPolynomial D.Slot k) :
    f (MvPolynomial.eval₂ c A.slot p) = MvPolynomial.eval₂ (f.comp c) (A.map f).slot p := by
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  exact funext (fun i => (slot_map f A i).symm)

/-- Inverse variables change by the same ring map and still solve the unit equations. -/
theorem syntaxAdmissible_map {R' : Type u} [CommRing R'] (f : R →+* R')
    (P : Presentation D k) (c : k →+* R) (A : SyntaxData D R)
    (t : Fin P.unitCount → R) (h : SyntaxAdmissible P c A t) :
    SyntaxAdmissible P (f.comp c) (A.map f) (fun a => f (t a)) := by
  obtain ⟨hd, he, hi, ha, hu⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g j ν hν
    exact (MvPolynomial.coeff_map _ _ _).trans ((congrArg f (hd g j ν hν)).trans f.map_zero)
  · intro a ν
    rw [← expand_map, ← expand_map, ← map_sub, MvPolynomial.coeff_map, he, map_zero]
  · intro a
    change (A.frame a).map f * (A.frameInverse a).map f = 1 ∧
      (A.frameInverse a).map f * (A.frame a).map f = 1
    simp only [← Matrix.map_mul, (hi a).1, (hi a).2, Matrix.map_one _ f.map_zero f.map_one,
      and_self]
  · intro a
    rw [← evalSlot_map, ha, map_zero]
  · intro a
    rw [← evalSlot_map, ← map_mul, hu, map_one]

/-- Coefficient change preserves every semantic equation and additional unit condition. -/
theorem semanticAdmissible_map {R' : Type u} [CommRing R'] (f : R →+* R')
    (P : Presentation D k) (c : k →+* R) (A : SemanticData D R)
    (h : SemanticAdmissible P c A) : SemanticAdmissible P (f.comp c) (A.map f) := by
  let N := extractObject P c ⟨A, h⟩
  have hn := syntaxAdmissible_map f P c N.data N.inverse N.admissible
  have hs := sound P (f.comp c) ⟨N.data.map f, _, hn⟩
  change SemanticAdmissible P (f.comp c) (A.coefficients.map f).evaluate at hs
  rwa [evaluate_map, evaluate_coefficients] at hs

namespace SemanticComparison

/-- The independent natural comparison also restricts to the new test algebras. -/
def map {R' : Type u} [CommRing R'] (f : R →+* R')
    {A B : SemanticData D R} (a : SemanticComparison A B) :
    SemanticComparison (A.map f) (B.map f) where
  onCarrier {S} _ _ s :=
    letI : Algebra R S := ((algebraMap R' S).comp f).toAlgebra
    a.onCarrier s
  natural := by
    intro S T _ _ _ _ g s x
    letI : Algebra R S := ((algebraMap R' S).comp f).toAlgebra
    letI : Algebra R T := ((algebraMap R' T).comp f).toAlgebra
    exact a.natural (⟨g.toRingHom, fun r => g.commutes (f r)⟩ : S →ₐ[R] T) s x
  primitive := by
    intro S _ _ g x
    letI : Algebra R S := ((algebraMap R' S).comp f).toAlgebra
    exact a.primitive g x
  edge := by
    intro S _ _ e x
    letI : Algebra R S := ((algebraMap R' S).comp f).toAlgebra
    exact a.edge e x
  frame := by
    intro S _ _ t x
    letI : Algebra R S := ((algebraMap R' S).comp f).toAlgebra
    exact a.frame t x
  fixedSort := by
    intro S _ _ s hs
    letI : Algebra R S := ((algebraMap R' S).comp f).toAlgebra
    exact a.fixedSort s hs
  parameter := congrArg (fun p => fun i => f (p i)) a.parameter

end SemanticComparison

namespace SyntaxComparison

/-- Every entry of a comparison and its inverse is sent through the coefficient map. -/
def map {R' : Type u} [CommRing R'] (f : R →+* R')
    {A B : SyntaxData D R} (a : SyntaxComparison A B) :
    SyntaxComparison (A.map f) (B.map f) where
  matrix s := (a.matrix s).map f
  inverse s := (a.inverse s).map f
  inverse_left := by
    intro s
    rw [← Matrix.map_mul, a.inverse_left, Matrix.map_one _ f.map_zero f.map_one]
  inverse_right := by
    intro s
    rw [← Matrix.map_mul, a.inverse_right, Matrix.map_one _ f.map_zero f.map_one]
  primitive := by
    intro g
    funext j
    have h := congrArg (MvPolynomial.map f) (congrFun (a.primitive g) j)
    simpa only [matrixPolynomial, map_substitute, map_sum, map_mul, MvPolynomial.map_C,
      MvPolynomial.map_X, SyntaxData.map, Matrix.map_apply] using h
  edge := by
    intro e
    exact (Matrix.map_mul.symm.trans ((congrArg (fun M => M.map f) (a.edge e)).trans Matrix.map_mul))
  frame := by
    intro t
    exact Matrix.map_mul.symm.trans (congrArg (fun M => M.map f) (a.frame t))
  fixedSort := by
    intro s hs
    rw [a.fixedSort s hs, Matrix.map_one _ f.map_zero f.map_one]
  parameter := congrArg (fun p => fun i => f (p i)) a.parameter

end SyntaxComparison

/-- Coefficient change is a functor on all syntax objects and comparisons. -/
def syntaxBaseChange {R' : Type u} [CommRing R'] (f : R →+* R')
    (P : Presentation D k) (c : k →+* R) :
    SyntaxObject P c ⥤ SyntaxObject P (f.comp c) where
  obj A := ⟨A.data.map f, (fun a => f (A.inverse a)),
    syntaxAdmissible_map f P c A.data A.inverse A.admissible⟩
  map a := a.map f
  map_id := by
    intro A
    apply SyntaxComparison.ext <;> funext s <;> exact Matrix.map_one _ f.map_zero f.map_one
  map_comp := by
    intros
    apply SyntaxComparison.ext <;> funext s <;> exact Matrix.map_mul

/-- Coefficient change is independently a functor on semantic objects and comparisons. -/
def semanticBaseChange {R' : Type u} [CommRing R'] (f : R →+* R')
    (P : Presentation D k) (c : k →+* R) :
    SemanticObject P c ⥤ SemanticObject P (f.comp c) where
  obj A := ⟨A.val.map f, semanticAdmissible_map f P c A.val A.property⟩
  map a := a.map f
  map_id := by intro A; apply SemanticComparison.ext; rfl
  map_comp := by intros; apply SemanticComparison.ext; rfl

/-- Transport along equality of semantic objects acts identically on every carrier. -/
private theorem eqToHom_carrier (P : Presentation D k) (c : k →+* R)
    {A B : SemanticObject P c} (h : A = B) {S : Type u} [CommRing S] [Algebra R S]
    (s : Fin D.carrierCount) (x : Fin (D.rank s) → S) :
    (eqToHom h : A ⟶ B).onCarrier s x = x := by
  cases h
  rfl

/-- Theorem 8.6: arbitrary coefficient change commutes with the complete
candidate evaluator as a natural isomorphism of groupoid functors. -/
theorem evaluation_baseChange {R' : Type u} [CommRing R'] (f : R →+* R')
    (P : Presentation D k) (c : k →+* R) :
    Nonempty (syntaxBaseChange f P c ⋙ evaluation P (f.comp c) ≅
      evaluation P c ⋙ semanticBaseChange f P c) := by
  let he (A : SyntaxObject P c) :
      (syntaxBaseChange f P c ⋙ evaluation P (f.comp c)).obj A =
      (evaluation P c ⋙ semanticBaseChange f P c).obj A :=
    Subtype.ext (evaluate_map f A.data)
  refine ⟨NatIso.ofComponents (fun A => eqToIso (he A)) ?_⟩
  intro A B g
  apply SemanticComparison.ext
  funext S _ _ s
  apply LinearEquiv.ext
  intro x
  change (eqToHom (he B)).onCarrier s ((g.map f).evaluate.onCarrier s x) =
    (g.evaluate.map f).onCarrier s ((eqToHom (he A)).onCarrier s x)
  rw [eqToHom_carrier, eqToHom_carrier]
  rfl


/-- The finite bound leaves only finitely many coefficient slots per primitive. -/
instance boundedMonomialFinite (D : DiagramSignature) (f : Fin D.primitiveCount) :
    Finite (D.Monomial f) := (Finsupp.finite_of_degree_le (σ := D.InputCoordinate f) (D.degree f)).to_subtype

/-- Definition 8.5's coefficient, matrix, and retained-parameter slots form a finite set. -/
instance slotFinite (D : DiagramSignature) : Finite D.Slot := by
  let E := Σ e : Fin D.edgeCount, Fin (D.rank (D.target e)) × Fin (D.rank (D.source e))
  let F := Σ a : Fin D.fixedCount, Fin (D.rank (D.fixedCarrier a)) × Fin (D.rank (D.fixedCarrier a))
  let C := Σ f : Fin D.primitiveCount, Fin (D.rank (D.output f)) × D.Monomial f
  let decode : C ⊕ E ⊕ F ⊕ F ⊕ Fin D.parameterCount → D.Slot
    | .inl ⟨f, j, ν⟩ => .coefficient f j ν
    | .inr (.inl ⟨e, i, j⟩) => .edge e i j
    | .inr (.inr (.inl ⟨a, i, j⟩)) => .frame a i j
    | .inr (.inr (.inr (.inl ⟨a, i, j⟩))) => .frameInverse a i j
    | .inr (.inr (.inr (.inr a))) => .parameter a
  apply Finite.of_surjective decode
  intro x
  cases x with
  | coefficient f j ν => exact ⟨.inl ⟨f, j, ν⟩, rfl⟩
  | edge e i j => exact ⟨.inr (.inl ⟨e, i, j⟩), rfl⟩
  | frame a i j => exact ⟨.inr (.inr (.inl ⟨a, i, j⟩)), rfl⟩
  | frameInverse a i j => exact ⟨.inr (.inr (.inr (.inl ⟨a, i, j⟩))), rfl⟩
  | «parameter» a => exact ⟨.inr (.inr (.inr (.inr a))), rfl⟩

/-- The extra polynomial and unit conditions, independently of the structural equations. -/
def AdditionalAdmissible (P : Presentation D k) (c : k →+* R) (A : SyntaxData D R) : Prop :=
  (∀ a, MvPolynomial.eval₂ c A.slot (P.additional a) = 0) ∧
  (∀ a, IsUnit (MvPolynomial.eval₂ c A.slot (P.unitPolynomial a)))

/-- The underlying presentation conditions before imposing additional equations and units. -/
def SyntaxStructurallyAdmissible (P : Presentation D k) (c : k →+* R)
    (A : SyntaxData D R) : Prop :=
  A.DegreeBounded ∧
  (∀ a ν, MvPolynomial.coeff ν
    (A.expand c (P.left a) - A.expand c (P.right a)) = 0) ∧
  (∀ a, A.frame a * A.frameInverse a = 1 ∧ A.frameInverse a * A.frame a = 1)

/-- A candidate satisfies the underlying presentation conditions. -/
theorem SyntaxAdmissible.structural {P : Presentation D k} {c : k →+* R}
    {A : SyntaxData D R} {inverse : Fin P.unitCount → R}
    (h : SyntaxAdmissible P c A inverse) : SyntaxStructurallyAdmissible P c A :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Definition 8.5 requires the additional equations and units to be invariant
under comparisons between records satisfying the underlying presentation conditions. -/
def AdditionalComparisonInvariant (P : Presentation D k) (c : k →+* R) : Prop :=
  ∀ (A B : SyntaxData D R), SyntaxStructurallyAdmissible P c A →
    SyntaxStructurallyAdmissible P c B → SyntaxComparison A B →
    (AdditionalAdmissible P c A ↔ AdditionalAdmissible P c B)

end SHIGURE.ConstrainedChanges.PolynomialCandidates
