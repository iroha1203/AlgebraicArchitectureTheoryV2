import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialLedgerPresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleNormalization

/-! # All ledger comparisons in the actual polynomial rule groupoid

The linear forms generated from the ledger display identify the three primitive
squares with the three ledger matrix squares. The comparison in Theorem 8.6
then takes each such matrix family to its literal one-letter rule word.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.LedgerPresentation

open CategoryTheory MvPolynomial
open SHIGURE.SemanticChanges
open scoped BigOperators

variable {k R : Type u} [CommRing k] [CommRing R]

private theorem matrixPolynomial_mul {I : Type} {l m n : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (N : Matrix (Fin m) (Fin l) R)
    (x : Fin l → MvPolynomial I R) :
    matrixPolynomial M (matrixPolynomial N x) = matrixPolynomial (M * N) x := by
  change (M.map (C : R →+* MvPolynomial I R)).mulVec
      ((N.map (C : R →+* MvPolynomial I R)).mulVec x) =
    ((M * N).map (C : R →+* MvPolynomial I R)).mulVec x
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]

private theorem aeval_matrixPolynomial {I J : Type} {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (x : I → MvPolynomial J R) (y : Fin m → MvPolynomial I R) :
    (fun i => aeval x (matrixPolynomial M y i)) = matrixPolynomial M (fun j => aeval x (y j)) := by
  funext i
  simp only [matrixPolynomial, map_sum, map_mul, aeval_C, MvPolynomial.algebraMap_eq]

private theorem matrixPolynomial_variables_injective (f : Fin signature.primitiveCount) :
    Function.Injective
      (fun M : Matrix (Fin (signature.rank (signature.output f)))
          (Fin (signature.rank (signature.input f 0))) R =>
        matrixPolynomial M (fun z => X (⟨0, z⟩ : signature.InputCoordinate f))) := by
  intro M N h
  ext i j
  let x (z : signature.InputCoordinate f) := (Pi.single j 1 : Fin (signature.rank (signature.input f 0)) → R) z.2
  have read (P : Matrix (Fin (signature.rank (signature.output f)))
        (Fin (signature.rank (signature.input f 0))) R) :
      aeval x (matrixPolynomial P (fun z => X (⟨0, z⟩ : signature.InputCoordinate f)) i) = P i j := by
    simp only [matrixPolynomial, map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
    exact congrFun (Matrix.mulVec_single_one P j) i
  have h' := congrArg (fun P : Fin (signature.rank (signature.output f)) →
      MvPolynomial (signature.InputCoordinate f) R => aeval x (P i)) h
  exact (read M).symm.trans (h'.trans (read N))

private abbrev CarrierUnits (R : Type u) [CommRing R] :=
  (s : Fin signature.carrierCount) → (Matrix (Fin (signature.rank s)) (Fin (signature.rank s)) R)ˣ

private abbrev CarrierMatrices (R : Type u) [CommRing R] :=
  (s : Fin signature.carrierCount) → Matrix (Fin (signature.rank s)) (Fin (signature.rank s)) R

private def primitiveCondition (A B : SyntaxData signature R) (M : CarrierMatrices R)
    (f : Fin signature.primitiveCount) : Prop :=
  matrixPolynomial (M (signature.output f)) (A.primitive f) =
    fun j => aeval (fun i : signature.InputCoordinate f =>
      matrixPolynomial (M (signature.input f i.1))
        (fun z => X (⟨i.1, z⟩ : signature.InputCoordinate f)) i.2) (B.primitive f j)

private theorem primitive_square_iff (A B : LedgerData R) (M : CarrierMatrices R)
    (f : Fin signature.primitiveCount) :
    primitiveCondition (encodeData A).coefficients (encodeData B).coefficients M f ↔
      M (signature.output f) * (declaredMap A f).matrix =
        (declaredMap B f).matrix * M (signature.input f 0) := by
  let x (i : signature.InputCoordinate f) :=
    matrixPolynomial (M (signature.input f i.1))
      (fun z => X (⟨i.1, z⟩ : signature.InputCoordinate f)) i.2
  let vars (z : Fin (signature.rank (signature.input f 0))) :
      MvPolynomial (signature.InputCoordinate f) R :=
    X ⟨0, z⟩
  change (matrixPolynomial (M (signature.output f)) ((encodeData A).coefficients.primitive f) =
      fun j => aeval x ((encodeData B).coefficients.primitive f j)) ↔ _
  rw [encodeData_coefficients, encodeData_coefficients, matrixPolynomial_mul, aeval_matrixPolynomial]
  have images : (fun z => aeval x (vars z)) = matrixPolynomial (M (signature.input f 0)) vars := by
    funext z
    exact aeval_X x ⟨0, z⟩
  change (matrixPolynomial (M (signature.output f) * (declaredMap A f).matrix) vars =
    matrixPolynomial (declaredMap B f).matrix (fun z => aeval x (vars z))) ↔ _
  rw [images, matrixPolynomial_mul]
  exact (matrixPolynomial_variables_injective f).eq_iff

/-- The two carrier units of a ledger comparison, indexed by their sort. -/
def comparisonUnits {A B : LedgerCandidate R} (m : LedgerMatrixComparison R A B) :
    CarrierUnits R :=
  Fin.cases m.atomic (fun _ => m.split)

private abbrev recordOf (A : LedgerCandidate R) : LedgerData R :=
  ledgerDataOfCoefficients R A.val

private abbrev unitSquare {A B : LedgerCandidate R} (m : LedgerMatrixComparison R A B)
    (f : Fin signature.primitiveCount) : Prop :=
  (comparisonUnits m (signature.output f)).val * (declaredMap (recordOf A) f).matrix =
    (declaredMap (recordOf B) f).matrix * (comparisonUnits m (signature.input f 0)).val

private theorem unitSquares {A B : LedgerCandidate R} (m : LedgerMatrixComparison R A B) :
    ∀ f : Fin signature.primitiveCount, unitSquare m f := by
  have p : unitSquare m (0 : Fin 3) := m.projection
  have i : unitSquare m (1 : Fin 3) := m.inclusion
  have j : unitSquare m (2 : Fin 3) := m.compaction
  intro f
  refine Fin.cases (motive := unitSquare m) p ?_ f
  intro f₁
  refine Fin.cases (motive := fun f => unitSquare m f.succ) i ?_ f₁
  intro f₂
  refine Fin.cases (motive := fun f => unitSquare m f.succ.succ) j ?_ f₂
  intro f₃
  exact f₃.elim0

private theorem primitiveCondition_ofUnits {A B : LedgerCandidate R}
    (m : LedgerMatrixComparison R A B) (f : Fin signature.primitiveCount) :
    primitiveCondition (encodeData (recordOf A)).coefficients (encodeData (recordOf B)).coefficients
      (fun s => (comparisonUnits m s).val) f :=
  (primitive_square_iff (recordOf A) (recordOf B) (fun s => (comparisonUnits m s).val) f).mpr
    (unitSquares m f)

/-- Assemble a comparison from units and the primitive conditions on arbitrary
coefficient records of the ledger signature. Only the atomic unit is fixed. -/
private def assembleComparison (A B : SyntaxData signature R) (M : CarrierUnits R)
    (hs : M 0 = 1) (hp : ∀ f, primitiveCondition A B (fun s => (M s).val) f) :
    SyntaxComparison A B where
  matrix s := (M s).val
  inverse s := (M s).inv
  inverse_left s := (M s).inv_val
  inverse_right s := (M s).val_inv
  primitive := hp
  edge e := e.elim0
  frame a := a.elim0
  fixedSort s h := by
    change s = 0 at h
    subst s
    exact congrArg (fun u : (Matrix (Fin 1) (Fin 1) R)ˣ => u.val) hs
  parameter := funext fun i => i.elim0

private def encodeComparison (A B : LedgerCandidate R) (m : LedgerMatrixComparison R A B) :
    SyntaxComparison (encodeData (ledgerEvaluation R A).val).coefficients
      (encodeData (ledgerEvaluation R B).val).coefficients :=
  assembleComparison (encodeData (recordOf A)).coefficients (encodeData (recordOf B)).coefficients
    (comparisonUnits m) m.atomic_identity (primitiveCondition_ofUnits m)

private def comparisonUnitAt {A B : SyntaxData signature R} (m : SyntaxComparison A B)
    (s : Fin signature.carrierCount) : (Matrix (Fin (signature.rank s)) (Fin (signature.rank s)) R)ˣ where
  val := m.matrix s
  inv := m.inverse s
  val_inv := m.inverse_right s
  inv_val := m.inverse_left s

private def decodeComparison (A B : LedgerCandidate R)
    (m : SyntaxComparison (encodeData (ledgerEvaluation R A).val).coefficients
      (encodeData (ledgerEvaluation R B).val).coefficients) :
    LedgerMatrixComparison R A B where
  split := comparisonUnitAt m 1
  atomic := comparisonUnitAt m 0
  atomic_identity := Units.ext (m.fixedSort 0 rfl)
  projection := (primitive_square_iff _ _ m.matrix 0).mp (m.primitive 0)
  inclusion := (primitive_square_iff _ _ m.matrix 1).mp (m.primitive 1)
  compaction := (primitive_square_iff _ _ m.matrix 2).mp (m.primitive 2)

/-- The three original ledger squares give exactly the three primitive squares
of the generated presentation. Both forward and inverse arrays are retained. -/
def comparisons (A B : LedgerCandidate R) :
    LedgerMatrixComparison R A B ≃
      SyntaxComparison (encodeData (ledgerEvaluation R A).val).coefficients
        (encodeData (ledgerEvaluation R B).val).coefficients where
  toFun := encodeComparison A B
  invFun := decodeComparison A B
  left_inv m := by
    cases m
    congr 1
  right_inv m := by
    apply SyntaxComparison.ext
    · funext s
      fin_cases s <;> rfl
    · funext s
      fin_cases s <;> rfl

private abbrev syntaxObject (c : k →+* R) (A : LedgerCandidate R) : SyntaxObject (presentation k) c :=
  extractObject (presentation k) c (encodeObject c (ledgerEvaluation R A))

/-- The closed expression of the actual rule system obtained by writing the
coefficients of the ledger primitives and applying its assembly rule. -/
def ruleVertex (c : k →+* R) (A : LedgerCandidate R) : PolynomialRules.Vertex (presentation k) c :=
  ⟨PolynomialRules.candidateOfWritten (presentation k) c
    (PolynomialRules.writeRecord (presentation k) c (syntaxObject c A))⟩

/-- The point of the comparison-word quotient represented by the closed ledger expression. -/
def ruleObject (c : k →+* R) (A : LedgerCandidate R) :
    SyntaxGroupoid (PolynomialRules.presentation (presentation k) c) :=
  (CategoryTheory.Quotient.functor (PolynomialRules.Relation (presentation k) c)).obj
    ((Quiver.FreeGroupoid.of (PolynomialRules.Vertex (presentation k) c)).obj (ruleVertex c A))

/-- Interpret any actual rule candidate as its original three ledger maps. -/
def ruleLedger (c : k →+* R) :
    SyntaxGroupoid (PolynomialRules.presentation (presentation k) c) → LedgerSemantic R :=
  fun a => decodeObject c ((PolynomialRules.actualEvaluation (presentation k) c).obj a)

/-- Reading the actual candidate expression recovers the three independent
ledger operations with their original argument and output types. -/
theorem evaluation_ruleObject (c : k →+* R) (A : LedgerCandidate R) :
    (PolynomialRules.actualEvaluation (presentation k) c).obj (ruleObject c A) =
      encodeObject c (ledgerEvaluation R A) :=
  (PolynomialRules.eval_written_normal (presentation k) c (syntaxObject c A)).trans
    (Subtype.ext (evaluate_coefficients (encodeData (ledgerEvaluation R A).val)))

/-- Reading an actual expression written from the six coefficients agrees
with the independent ledger evaluator. -/
theorem ruleLedger_ruleObject (c : k →+* R) (A : LedgerCandidate R) :
    ruleLedger c (ruleObject c A) = ledgerEvaluation R A := by
  exact (congrArg (decodeObject c) (evaluation_ruleObject c A)).trans
    ((objects c).left_inv (ledgerEvaluation R A))

/-- Every expression of the actual rule groupoid is isomorphic to one written
from its recovered six ledger coefficients. -/
theorem ruleObject_recovery (c : k →+* R)
    (a : SyntaxGroupoid (PolynomialRules.presentation (presentation k) c)) :
    ∃ A : LedgerCandidate R, ruleLedger c a = ledgerEvaluation R A ∧
      Nonempty (a ≅ ruleObject c A) := by
  obtain ⟨A, h⟩ := (ledgerEvaluation_bijective R).surjective (ruleLedger c a)
  let F := PolynomialRules.actualEvaluation (presentation k) c
  letI : F.IsEquivalence :=
    (PolynomialRules.actualEquivalence (presentation k) c).isEquivalence_functor
  refine ⟨A, h.symm, ⟨F.preimageIso (eqToIso ?_)⟩⟩
  change F.obj a = F.obj (ruleObject c A)
  rw [show F.obj (ruleObject c A) = encodeObject c (ledgerEvaluation R A) from evaluation_ruleObject c A,
    h]
  exact ((objects c).right_inv (F.obj a)).symm

private theorem vertex_coefficients (c : k →+* R) (A : LedgerCandidate R) :
    (ruleVertex c A).candidate.eval.val.coefficients =
      (encodeData (ledgerEvaluation R A).val).coefficients :=
  congrArg (fun B : SemanticObject (presentation k) c => B.val.coefficients) (evaluation_ruleObject c A)

private def comparisonCongr {A A' B B' : SyntaxData signature R} (s : A = A') (t : B = B') :
    SyntaxComparison A B ≃ SyntaxComparison A' B' := by
  cases s
  cases t
  exact Equiv.refl _

private theorem comparisonCongr_matrix {A A' B B' : SyntaxData signature R} (s : A = A') (t : B = B')
    (m : SyntaxComparison A B) : (comparisonCongr s t m).matrix = m.matrix := by
  cases s
  cases t
  rfl

private theorem comparisonCongr_inverse {A A' B B' : SyntaxData signature R} (s : A = A') (t : B = B')
    (m : SyntaxComparison A B) : (comparisonCongr s t m).inverse = m.inverse := by
  cases s
  cases t
  rfl

/-- Every comparison of coefficient candidates is an admissible matrix label
between their actual recursively evaluated rule expressions. -/
def labels (c : k →+* R) (A B : LedgerCandidate R) :
    LedgerMatrixComparison R A B ≃
      PolynomialRules.MatrixLabel c (ruleVertex c A).candidate.eval (ruleVertex c B).candidate.eval :=
  (comparisons A B).trans
    (comparisonCongr (vertex_coefficients c A).symm (vertex_coefficients c B).symm)

/-- Actual labels retain the whole array of forward matrices. -/
theorem label_matrix (c : k →+* R) {A B : LedgerCandidate R} (m : LedgerMatrixComparison R A B)
    (s : Fin signature.carrierCount) :
    (labels c A B m).matrix s = ↑(comparisonUnits m s) :=
  congrFun (comparisonCongr_matrix _ _ (comparisons A B m)) s

/-- Actual labels retain the whole array of inverse matrices. -/
theorem label_inverse (c : k →+* R) {A B : LedgerCandidate R} (m : LedgerMatrixComparison R A B)
    (s : Fin signature.carrierCount) :
    (labels c A B m).inverse s = ↑((comparisonUnits m s)⁻¹) :=
  congrFun (comparisonCongr_inverse _ _ (comparisons A B m)) s

/-- The comparison represented by the rule word consisting of the one
compared matrix family. The inverse recovers all matrices of any quotient word. -/
def wordComparisons (c : k →+* R) (A B : LedgerCandidate R) :
    LedgerMatrixComparison R A B ≃ (ruleObject c A ⟶ ruleObject c B) where
  toFun m := (CategoryTheory.Quotient.functor (PolynomialRules.Relation (presentation k) c)).map
    (PolynomialRules.letter (presentation k) c (ruleVertex c A) (ruleVertex c B) (labels c A B m))
  invFun f := (labels c A B).symm ((PolynomialRules.coefficientNormalization (presentation k) c).map f)
  left_inv m := by
    change (labels c A B).symm ((PolynomialRules.coefficientNormalization (presentation k) c).map
      ((CategoryTheory.Quotient.functor (PolynomialRules.Relation (presentation k) c)).map
        (PolynomialRules.letter (presentation k) c (ruleVertex c A) (ruleVertex c B) (labels c A B m)))) = m
    rw [PolynomialRules.coefficientNormalization_letter, Equiv.symm_apply_apply]
  right_inv f := by
    change (CategoryTheory.Quotient.functor (PolynomialRules.Relation (presentation k) c)).map
      (PolynomialRules.letter (presentation k) c (ruleVertex c A) (ruleVertex c B)
        (labels c A B ((labels c A B).symm
          ((PolynomialRules.coefficientNormalization (presentation k) c).map f)))) = f
    rw [Equiv.apply_symm_apply]
    exact PolynomialRules.oneLetter_evaluation (presentation k) c _ _ f

private theorem equalityComparison_apply (c : k →+* R)
    {A B : SemanticObject (rawPresentation signature k) c} (h : A = B)
    {T : Type u} [CommRing T] [Algebra R T] (s : Fin signature.carrierCount)
    (x : Fin (signature.rank s) → T) :
    (eqToHom h : A ⟶ B).onCarrier s x = x := by
  cases h
  rfl

private theorem matrixMeaning_apply (c : k →+* R)
    (A B : SemanticObject (rawPresentation signature k) c)
    (m : PolynomialRules.MatrixLabel c A B) {T : Type u} [CommRing T] [Algebra R T]
    (s : Fin signature.carrierCount) (x : Fin (signature.rank s) → T) :
    (PolynomialRules.matrixMeaning c A B m).onCarrier s x =
      (NaturalLinearMap.ofMatrix (m.matrix s)).run x := by
  change (PolynomialRules.recoveredIso c B).hom.onCarrier s
    (m.evaluate.onCarrier s ((PolynomialRules.recoveredIso c A).inv.onCarrier s x)) = _
  let hA : (evaluation (rawPresentation signature k) c).obj (extractObject _ c A) = A :=
    Subtype.ext (evaluate_coefficients A.val)
  let hB : (evaluation (rawPresentation signature k) c).obj (extractObject _ c B) = B :=
    Subtype.ext (evaluate_coefficients B.val)
  change (eqToHom hB).onCarrier s (m.evaluate.onCarrier s ((eqToHom hA.symm).onCarrier s x)) = _
  rw [equalityComparison_apply, equalityComparison_apply]
  rfl

/-- Theorem 8.6 evaluates the actual one-letter ledger word by the input
matrix, on every test algebra and every state vector. -/
theorem evaluation_wordComparison (c : k →+* R) {A B : LedgerCandidate R}
    (m : LedgerMatrixComparison R A B) {T : Type u} [CommRing T] [Algebra R T]
    (s : Fin signature.carrierCount) (x : Fin (signature.rank s) → T) :
    ((PolynomialRules.actualEvaluation (presentation k) c).map (wordComparisons c A B m)).onCarrier s x =
      (NaturalLinearMap.ofMatrix (comparisonUnits m s).val).run x := by
  change ((PolynomialRules.ruleEvaluation (presentation k) c).map
    ((CategoryTheory.Quotient.functor (PolynomialRules.Relation (presentation k) c)).map
      (PolynomialRules.letter (presentation k) c (ruleVertex c A) (ruleVertex c B)
        (labels c A B m)))).hom.onCarrier s x = _
  rw [PolynomialRules.evaluation_letter, matrixMeaning_apply, label_matrix]

/-- The literal evaluator and the independent ledger comparison equivalence
have the same effect on both carriers and on all coefficient algebras. -/
theorem evaluation_ledgerComparisons (c : k →+* R) (A B : LedgerCandidate R) :
    ∃ e : LedgerMatrixComparison R A B ≃
      LedgerSemanticComparison R (ledgerEvaluation R A) (ledgerEvaluation R B),
      ∀ (m) (T : Type u) [CommRing T] [Algebra R T] (x : Fin 2 → T) (y : Fin 1 → T),
        ((PolynomialRules.actualEvaluation (presentation k) c).map
          (wordComparisons c A B m)).onCarrier 1 x = (e m).split.hom.run x ∧
        ((PolynomialRules.actualEvaluation (presentation k) c).map
          (wordComparisons c A B m)).onCarrier 0 y = (e m).atomic.hom.run y := by
  obtain ⟨e, he⟩ := ledger_comparisons_complete R A B
  refine ⟨e, fun m T _ _ x y => ⟨?_, ?_⟩⟩
  · rw [evaluation_wordComparison, NaturalLinearMap.run_eq_mulVec (e m).split.hom, (he m).1]
    rfl
  · rw [evaluation_wordComparison, NaturalLinearMap.run_eq_mulVec (e m).atomic.hom, (he m).2]
    rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidates.LedgerPresentation
