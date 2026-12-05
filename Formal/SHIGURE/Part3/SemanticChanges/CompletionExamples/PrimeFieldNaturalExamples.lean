import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearChangeExamples
import Formal.SHIGURE.Part2.Tensor.FrobeniusExample

/-! # Example 7.10(b) on every prime field and its polynomial algebra

## Implementation notes

The unary presentation and the actual Part I preservation predicate are the
existing ones. Power and identity primitives are independent natural semantic
families on all algebras, before coefficients are extracted. Primality is used
only for the finite-field equation and its polynomial counterexample. The
Frobenius results and tensor-term evaluations are the completed Part II APIs.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.CompletionExamples.PrimeFieldNaturalExamples

open CategoryTheory MvPolynomial TensorProduct
open scoped TensorProduct
open PolynomialRealizations ConstrainedChanges.PolynomialNaturalMaps
open PolynomialRealizations.LinearChangeExamples (unarySignature unaryTheory unaryTerm)

/-- The actual power primitive is independently natural over all coefficient algebras. -/
def powerNatural (p : ℕ) : NaturalStructure (ZMod p) unarySignature (fun _ => 1) where
  total _ :=
    { app := fun _ _ _ x _ => x ⟨⟨(), .here⟩, 0⟩ ^ p
      naturality := fun f _ _ => map_pow f _ _ }
  quantity q := nomatch q

/-- The identity primitive is supplied on all algebras of the same prime-field base. -/
def identityNatural (p : ℕ) : NaturalStructure (ZMod p) unarySignature (fun _ => 1) where
  total _ :=
    { app := fun _ _ _ x _ => x ⟨⟨(), .here⟩, 0⟩
      naturality := fun _ _ _ => rfl }
  quantity q := nomatch q

/-- The unchanged unary theory contains the independent power model at every base. -/
def powerModel (p : ℕ) : NaturalModel (ZMod p) unaryTheory (fun _ => 1) :=
  ⟨powerNatural p, fun _ _ _ name => nomatch name⟩

/-- The second endpoint is an independent actual identity model of that same theory. -/
def identityModel (p : ℕ) : NaturalModel (ZMod p) unaryTheory (fun _ => 1) :=
  ⟨identityNatural p, fun _ _ _ name => nomatch name⟩

/-- The original unary term evaluates to the actual power primitive at every algebra input. -/
theorem unaryTerm_power (p : ℕ) (S : Type) [CommRing S] [Algebra (ZMod p) S] (x : S) :
    unaryTerm.totalValue ((powerModel p).evaluate S).obj
      (Assignment.cons (fun _ => x) Assignment.empty) 0 = x ^ p := rfl

/-- The same actual term in the independent second model evaluates to its input. -/
theorem unaryTerm_identity (p : ℕ) (S : Type) [CommRing S] [Algebra (ZMod p) S] (x : S) :
    unaryTerm.totalValue ((identityModel p).evaluate S).obj
      (Assignment.cons (fun _ => x) Assignment.empty) 0 = x := rfl

/-- The Part III primitive's native value is the completed Part II Frobenius term value. -/
theorem unaryTerm_tensor_native (p : ℕ) (x : ZMod p) :
    unaryTerm.totalValue ((powerModel p).evaluate (ZMod p)).obj
      (Assignment.cons (fun _ => x) Assignment.empty) 0 =
    (TensorRealization.scalarPowerTerm p).eval (TensorRealization.scalarRingStructure (ZMod p))
      (fun _ => x) :=
  (TensorRealization.scalarPowerTerm_eval p x).symm

/-- Every prime-field input gives the same actual term value in both endpoints. -/
theorem unaryTerm_baseField (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    unaryTerm.totalValue ((powerModel p).evaluate (ZMod p)).obj
        (Assignment.cons (fun _ => x) Assignment.empty) 0 =
      unaryTerm.totalValue ((identityModel p).evaluate (ZMod p)).obj
        (Assignment.cons (fun _ => x) Assignment.empty) 0 :=
  (unaryTerm_tensor_native p x).trans (TensorRealization.frobenius_term_native p x)

/-- Identity carriers really form an actual model arrow over the base field alone. -/
def baseFieldModelHom (p : ℕ) [Fact p.Prime] :
    (powerModel p).evaluate (ZMod p) ⟶ (identityModel p).evaluate (ZMod p) :=
  ObjectProperty.homMk {
    onSort := fun _ x => x
    total_comm := fun f xs => by
      cases f
      funext j
      have coordinate : j = 0 := Subsingleton.elim _ _
      subst j
      change (xs .here 0 : ZMod p) ^ p = xs .here 0
      exact TensorRealization.zmod_frobenius p (xs .here 0)
    relation_mem := fun r => nomatch r
    partial_mem := fun q => nomatch q
    partial_comm := fun q => nomatch q
    quantity_comm := fun q => nomatch q }

/-- The base-field model arrow keeps the entire original carrier function unchanged. -/
theorem baseFieldModelHom_apply (p : ℕ) [Fact p.Prime] (x : Fin 1 → ZMod p) :
    (baseFieldModelHom p).hom.onSort () x = x := rfl

/-- The same actual term values disagree at the polynomial-algebra input `X`. -/
theorem unaryTerm_polynomial_ne (p : ℕ) [Fact p.Prime] :
    unaryTerm.totalValue ((powerModel p).evaluate (Polynomial (ZMod p))).obj
        (Assignment.cons (fun _ => (Polynomial.X : Polynomial (ZMod p))) Assignment.empty) 0 ≠
      unaryTerm.totalValue ((identityModel p).evaluate (Polynomial (ZMod p))).obj
        (Assignment.cons (fun _ => (Polynomial.X : Polynomial (ZMod p))) Assignment.empty) 0 := by
  intro same
  apply TensorRealization.frobenius_term_polynomial p
  rw [TensorRealization.scalarPowerTerm_eval_extended]
  change ((Polynomial.X : Polynomial (ZMod p)) ^ p) ⊗ₜ[ZMod p] (1 : ZMod p) =
    (Polynomial.X : Polynomial (ZMod p)) ⊗ₜ[ZMod p] (1 : ZMod p)
  exact congrArg (fun x : Polynomial (ZMod p) => x ⊗ₜ[ZMod p] (1 : ZMod p)) same

/-- The original residual is itself a natural semantic family, not a chosen polynomial presentation. -/
def frobeniusResidual (p : ℕ) : NaturalMap (ZMod p) Unit Unit where
  app _ _ _ x _ := x () ^ p - x ()
  naturality f x _ := by simp only [map_sub, map_pow, Function.comp_apply]

/-- The residual family is zero at every native prime-field point. -/
theorem frobeniusResidual_baseField (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    (frobeniusResidual p).app (ZMod p) (fun _ => x) () = 0 :=
  sub_eq_zero.mpr (TensorRealization.zmod_frobenius p x)

/-- The completed Part II polynomial counterexample is a nonzero value of that same natural family. -/
theorem frobeniusResidual_polynomial (p : ℕ) [Fact p.Prime] :
    (frobeniusResidual p).app (Polynomial (ZMod p))
      (fun _ => (Polynomial.X : Polynomial (ZMod p))) () ≠ 0 :=
  TensorRealization.polynomial_frobenius_fails p

/-- All-algebra generic extraction retains a nonzero coefficient polynomial despite zero base-field values. -/
theorem frobeniusResidual_extract_ne_zero (p : ℕ) [Fact p.Prime] :
    extract (frobeniusResidual p) () ≠ 0 := by
  intro zero
  have evaluated := evaluate_extract_apply (frobeniusResidual p) (Polynomial (ZMod p))
    (fun _ => (Polynomial.X : Polynomial (ZMod p))) ()
  rw [zero, map_zero] at evaluated
  exact frobeniusResidual_polynomial p evaluated.symm

/-- Base-field equality does not satisfy the existing actual all-algebra state-preservation predicate. -/
theorem identity_not_preserves_all (p : ℕ) [Fact p.Prime] :
    ¬ LinearPreservesAll (Interpretation.identity unaryTheory) (powerModel p) (identityModel p)
      (identityLinearStateFamily (ZMod p) (fun _ => 1)) := by
  intro preserves
  let S := Polynomial (ZMod p)
  let h := (preserves S).toModelHom
  let f : (powerModel p).evaluate S ⟶ (identityModel p).evaluate S :=
    h ≫ eqToHom (congrArg (fun F : Model unaryTheory ⥤ Model unaryTheory =>
      F.obj ((identityModel p).evaluate S)) (Interpretation.pullback_identity unaryTheory))
  have readout (x : Fin 1 → S) : f.hom.onSort () x = x := by
    simp only [f, Model.comp_apply, Model.eqToHom_apply]
    rfl
  let xs : Assignment ((powerModel p).evaluate S).obj.carrier [()] :=
    Assignment.cons (fun _ => (Polynomial.X : S)) Assignment.empty
  have equation := congrArg (fun x : Fin 1 → S => x 0) (f.hom.total_comm () xs)
  change f.hom.onSort () (fun _ => (Polynomial.X : S) ^ p) 0 =
    f.hom.onSort () (fun _ => (Polynomial.X : S)) 0 at equation
  rw [readout, readout] at equation
  exact unaryTerm_polynomial_ne p equation

/-- The arbitrary-prime construction specializes to the original completed characteristic-two square model. -/
theorem powerModel_two : powerModel 2 = PolynomialRealizations.LinearChangeExamples.squareModel := rfl

end SHIGURE.SemanticChanges.CompletionExamples.PrimeFieldNaturalExamples
