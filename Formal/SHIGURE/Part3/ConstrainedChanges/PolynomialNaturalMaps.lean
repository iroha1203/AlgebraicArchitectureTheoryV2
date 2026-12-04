import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Natural polynomial maps and the generic input

Lemma 8.4: a natural family on all commutative algebras is determined by
its value at the variables of the polynomial algebra.

## Implementation notes

The semantic input consists of actual functions on every algebra, with
naturality under every algebra homomorphism. It contains no polynomial
presentation. Evaluation at the generic tuple constructs that presentation.
The algebra universe contains the coefficient ring and the input variables;
in particular it contains the generic polynomial algebra itself.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialNaturalMaps

open MvPolynomial

variable (R : Type u) [CommRing R] (ι κ : Type u)

/-- The semantic natural maps of Lemma 8.4, before choosing coordinates. -/
structure NaturalMap where
  /-- The actual function on the points of each coefficient algebra. -/
  app (S : Type u) [CommRing S] [Algebra R S] : (ι → S) → κ → S
  /-- Naturality is imposed for all coefficient homomorphisms, without flatness. -/
  naturality {S T : Type u} [CommRing S] [CommRing T]
      [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (x : ι → S) (i : κ) :
    f (app S x i) = app T (f ∘ x) i

variable {R ι κ}

/-- Extensionality of semantic natural maps; the proof fields add no choices. -/
@[ext] theorem NaturalMap.ext {F G : NaturalMap R ι κ}
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S], F.app S = G.app S) : F = G := by
  cases F with
  | mk f hf =>
    cases G with
    | mk g hg =>
      have e : f = g := by
        funext S inst alg
        exact h S
      cases e
      rfl

/-- Evaluate a tuple of polynomials on all algebras using mathlib's `aeval`. -/
def evaluate (p : κ → MvPolynomial ι R) : NaturalMap R ι κ where
  app _ _ _ x i := aeval x (p i)
  naturality f x i := comp_aeval_apply x f (p i)

/-- Extract the coefficient polynomials at the generic input, as in Lemma 8.4. -/
def extract (F : NaturalMap R ι κ) : κ → MvPolynomial ι R :=
  F.app (MvPolynomial ι R) X

/-- The extracted polynomial evaluates to the original map on every algebra. -/
theorem evaluate_extract_apply (F : NaturalMap R ι κ)
    (S : Type u) [CommRing S] [Algebra R S] (x : ι → S) (i : κ) :
    aeval x (extract F i) = F.app S x i := by
  have h := F.naturality (aeval x) (X : ι → MvPolynomial ι R) i
  simpa only [extract, Function.comp_def, aeval_X] using h

/-- Extracting an evaluated polynomial preserves every coefficient. -/
theorem extract_evaluate (p : κ → MvPolynomial ι R) : extract (evaluate p) = p := by
  funext i
  exact aeval_X_left_apply (p i)

/-- Evaluation after extraction recovers the entire semantic family. -/
theorem evaluate_extract (F : NaturalMap R ι κ) : evaluate (extract F) = F := by
  apply NaturalMap.ext
  intro S inst alg
  funext x i
  exact evaluate_extract_apply F S x i

/-- Lemma 8.4's polynomial correspondence, valid also for empty input/output types. -/
def polynomialEquiv : (κ → MvPolynomial ι R) ≃ NaturalMap R ι κ where
  toFun := evaluate
  invFun := extract
  left_inv := extract_evaluate
  right_inv := evaluate_extract

/-- Uniqueness is equality of polynomials, rather than equality on one ring's points. -/
theorem evaluate_injective : Function.Injective (evaluate (R := R) (ι := ι) (κ := κ)) :=
  polynomialEquiv.injective

end SHIGURE.ConstrainedChanges.PolynomialNaturalMaps
