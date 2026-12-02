import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialDiagrams

/-! # Polynomial generating expressions and their normal forms

Definition 8.5 permits scalar and variable leaves and finite sums and products.
Normalizing the polynomial components leaves typed matrices, retained parameters,
and the inverse entries of the unit equations in the resulting record.
-/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates

open CategoryTheory MvPolynomial

variable (R : Type u) [CommRing R]

/-- Finite sums and products for the generator `H_poly` of Definition 8.5.
Negative coefficients are allowed as scalar leaves over the coefficient ring. -/
inductive PolynomialExpression (I : Type v) (A : Type u) where
  | scalar (a : A)
  | variable (i : I)
  | add (p q : PolynomialExpression I A)
  | mul (p q : PolynomialExpression I A)

namespace PolynomialExpression

/-- Polynomial normal form of a finite expression. -/
def normalize {I : Type v} {A : Type u} [CommRing A] : PolynomialExpression I A → MvPolynomial I A
  | .scalar a => C a
  | .variable i => X i
  | .add p q => normalize p + normalize q
  | .mul p q => normalize p * normalize q

/-- Finite repeated multiplication, retaining zero exponents and empty products. -/
def power {I : Type v} {A : Type u} [CommRing A] (p : PolynomialExpression I A) :
    ℕ → PolynomialExpression I A
  | 0 => .scalar 1
  | n + 1 => .mul p (power p n)

/-- Write an actual polynomial monomial as a finite product expression. -/
def monomialExpression {I : Type v} {A : Type u} [CommRing A] (ν : I →₀ ℕ) (a : A) :
    PolynomialExpression I A := by
  classical
  exact ν.support.toList.foldr
    (fun i p => .mul (power (.variable i) (ν i)) p) (.scalar a)

/-- Every ordinary polynomial has a finite sum/product expression; this
construction retains no additional proof or witness in its normal form. -/
def encode {I : Type v} {A : Type u} [CommRing A] (p : MvPolynomial I A) :
    PolynomialExpression I A := by
  classical
  exact p.support.toList.foldr
    (fun ν q => .add (monomialExpression ν (MvPolynomial.coeff ν p)) q) (.scalar 0)

/-- Repeated multiplication of an expression gives its polynomial power. -/
private theorem normalize_power {I : Type v} {A : Type u} [CommRing A]
    (p : PolynomialExpression I A) (n : ℕ) :
    (power p n).normalize = p.normalize ^ n := by
  induction n with
  | zero => simp only [power, normalize, map_one, pow_zero]
  | succ n ih => simp only [power, normalize, ih, pow_succ']

/-- A product of variable powers restores the monomial at its given coefficient. -/
private theorem normalize_monomial {I : Type v} {A : Type u} [CommRing A]
    (ν : I →₀ ℕ) (a : A) :
    (monomialExpression ν a).normalize = MvPolynomial.monomial ν a := by
  classical
  have product (l : List I) :
      (l.foldr (fun i p => mul (power (.variable i) (ν i)) p) (.scalar a)).normalize =
        (l.map (fun i => (X i : MvPolynomial I A) ^ ν i)).prod * C a := by
    induction l with
    | nil => simp only [List.foldr_nil, normalize, List.map_nil, List.prod_nil, one_mul]
    | cons i l ih =>
      simp only [List.foldr_cons, normalize, normalize_power, ih, List.map_cons, List.prod_cons,
        mul_assoc]
  simpa only [monomialExpression, product, Finset.prod_map_toList, MvPolynomial.monomial_eq,
    Finsupp.prod] using mul_comm (ν.support.prod (fun i => (X i : MvPolynomial I A) ^ ν i)) (C a)

/-- The sum/product normalization computes the original coefficient array. -/
theorem normalize_encode {I : Type v} {A : Type u} [CommRing A] (p : MvPolynomial I A) :
    (encode p).normalize = p := by
  classical
  have total (l : List (I →₀ ℕ)) :
      (l.foldr (fun ν q => add (monomialExpression ν (MvPolynomial.coeff ν p)) q)
        (.scalar 0)).normalize =
        (l.map (fun ν => MvPolynomial.monomial ν (MvPolynomial.coeff ν p))).sum := by
    induction l with
    | nil => simp only [List.foldr_nil, normalize, map_zero, List.map_nil, List.sum_nil]
    | cons ν l ih =>
      simp only [List.foldr_cons, normalize, normalize_monomial, ih, List.map_cons, List.sum_cons]
  rw [encode, total, Finset.sum_map_toList, MvPolynomial.support_sum_monomial_coeff]

end PolynomialExpression

variable {D : DiagramSignature} {k : Type u} [CommRing k]

/-- Raw `H_poly` records use finite expressions for each primitive polynomial.
Matrix entries, inverse entries, and retained parameters are the coefficient
parameters of the corresponding rules. -/
structure ExpressionData where
  primitive : (f : Fin D.primitiveCount) → Fin (D.rank (D.output f)) →
    PolynomialExpression (D.InputCoordinate f) R
  edge : (e : Fin D.edgeCount) → Matrix
    (Fin (D.rank (D.target e))) (Fin (D.rank (D.source e))) R
  frame : (a : Fin D.fixedCount) → Matrix
    (Fin (D.rank (D.fixedCarrier a))) (Fin (D.rank (D.fixedCarrier a))) R
  frameInverse : (a : Fin D.fixedCount) → Matrix
    (Fin (D.rank (D.fixedCarrier a))) (Fin (D.rank (D.fixedCarrier a))) R
  parameter : Fin D.parameterCount → R

namespace ExpressionData

variable {R}

/-- The normal form of the generating rules is the actual coefficient record. -/
def normalize (A : ExpressionData (D := D) R) : SyntaxData D R where
  primitive f j := (A.primitive f j).normalize
  edge := A.edge
  frame := A.frame
  frameInverse := A.frameInverse
  parameter := A.parameter

/-- A canonical expression representative of every coefficient record. -/
def encode (A : SyntaxData D R) : ExpressionData (D := D) R where
  primitive f j := PolynomialExpression.encode (A.primitive f j)
  edge := A.edge
  frame := A.frame
  frameInverse := A.frameInverse
  parameter := A.parameter

/-- The complete array is restored by normalizing its expression representative. -/
theorem normalize_encode (A : SyntaxData D R) : (encode A).normalize = A := by
  apply SyntaxData.ext
  · funext f j
    exact PolynomialExpression.normalize_encode _
  all_goals rfl

end ExpressionData

/-- The domain conditions of `H_poly` are exactly the residual, fixed,
and unit equations. Inverse parameters remain explicit until normalization. -/
structure ExpressionObject (P : Presentation D k) (c : k →+* R) where
  data : ExpressionData (D := D) R
  inverse : Fin P.unitCount → R
  admissible : SyntaxAdmissible P c data.normalize inverse

/-- Normalize a generating expression candidate. -/
def ExpressionObject.normalize {R : Type u} [CommRing R]
    {P : Presentation D k} {c : k →+* R}
    (A : ExpressionObject R P c) : SyntaxObject P c :=
  ⟨A.data.normalize, A.inverse, A.admissible⟩

/-- Expression witnesses are identified precisely when their coefficient
records and unique inverse parameters agree, as in Definition 8.5. -/
def expressionSetoid (P : Presentation D k) (c : k →+* R) :
    Setoid (ExpressionObject R P c) := Setoid.ker ExpressionObject.normalize

/-- The normal-form candidates generated by finite sums and products. -/
abbrev NormalExpressionObject (P : Presentation D k) (c : k →+* R) :=
  Quotient (expressionSetoid R P c)

/-- Well-defined normalization after imposing the coefficient-array relations. -/
def normalExpression (P : Presentation D k) (c : k →+* R) :
    NormalExpressionObject R P c → SyntaxObject P c :=
  Quotient.lift ExpressionObject.normalize (fun _ _ h => h)

/-- Definition 8.5: every syntax record, and no additional expression witness,
is present among the normal-form `H_poly` candidates. -/
theorem normalExpression_bijective (P : Presentation D k) (c : k →+* R) :
    Function.Bijective (normalExpression R P c) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact fun h => Quotient.sound h
  · intro A
    let a : ExpressionObject R P c :=
      ⟨ExpressionData.encode A.data, A.inverse,
        by simpa only [ExpressionData.normalize_encode] using A.admissible⟩
    refine ⟨Quotient.mk _ a, SyntaxObject.ext_data P c _ A ?_⟩
    exact ExpressionData.normalize_encode A.data

end SHIGURE.ConstrainedChanges.PolynomialCandidates
