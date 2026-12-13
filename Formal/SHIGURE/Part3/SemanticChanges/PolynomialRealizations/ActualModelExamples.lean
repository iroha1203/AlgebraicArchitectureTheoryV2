import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalModels
import Formal.SHIGURE.Part3.ConstrainedChanges.NaturalLinearMatrices
import Mathlib.Data.ZMod.Basic

/-! # A many-sort nonlinear primitive model with a required Law

State, parameter and observation-value sorts are independent. The primitive
state operation is x²+p, the quantity is x², and the observation is x² in
the separate value sort. The required Law compares the quantity to the state
operation at the nullary zero parameter. These are polynomial primitives,
not multilinear primitives applied repeatedly inside a term.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.ActualModelExamples

open CategoryTheory ConstrainedChanges.PolynomialNaturalMaps

/-- Independent state, fixed-parameter and observation-value roles. -/
inductive SortName | state | parameter | value
  deriving DecidableEq

/-- The signature distinguishes state dynamics, parameter constants and observation. -/
inductive Total | mix | zero | observe
  deriving DecidableEq

/-- All three sorts have rank one; total and quantity primitives are distinct. -/
def signature : Signature.{0} where
  SortType := SortName
  Total := Total
  Rel := Empty
  Partial := Empty
  Quantity := Unit
  totalArity
    | .mix => ⟨[.state, .parameter], .state⟩
    | .zero => ⟨[], .parameter⟩
    | .observe => ⟨[.state], .value⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity _ := ⟨[.state], .state⟩

/-- The three-sort signature declares no relations, as required for the polynomial models of Theorem
7.8. -/
instance : IsEmpty signature.Rel := ⟨fun r => nomatch r⟩
/-- The three-sort signature has only total primitives, so evaluation in Theorem 7.8 needs no
partial domains. -/
instance : IsEmpty signature.Partial := ⟨fun p => nomatch p⟩

/-- Raw semantic operations, defined before extracting any coefficients. -/
def natural : NaturalStructure ℤ signature (fun _ => 1) where
  total
    | .mix =>
      { app := fun _ _ _ x _ =>
          x ⟨⟨.state, .here⟩, 0⟩ ^ 2 + x ⟨⟨.parameter, .there .here⟩, 0⟩
        naturality := fun f x _ => by simp only [map_add, map_pow, Function.comp_apply] }
    | .zero =>
      { app := fun _ _ _ _ _ => 0
        naturality := fun f _ _ => map_zero f }
    | .observe =>
      { app := fun _ _ _ x _ => x ⟨⟨.state, .here⟩, 0⟩ ^ 2
        naturality := fun f x _ => map_pow f _ _ }
  quantity _ :=
    { app := fun _ _ _ x _ => x ⟨⟨.state, .here⟩, 0⟩ ^ 2
      naturality := fun f x _ => map_pow f _ _ }

/-- The quantity term retains the original marked primitive symbol. -/
def quantityTerm : Term signature [.state] .state :=
  Term.app (sig := signature) (.quantity ())
    (Term.argsCons (sig := signature) (Γ := [.state]) (.var .here) Term.argsNil)

/-- The zero parameter is a nullary primitive term in the state context. -/
def zeroTerm : Term signature [.state] .parameter :=
  Term.app (sig := signature) (.total .zero) (Term.argsNil (sig := signature) (Γ := [.state]))

/-- A genuinely typed two-input primitive applied to state and nullary parameter. -/
def mixAtZero : Term signature [.state] .state :=
  Term.app (sig := signature) (.total .mix) (Term.argsCons (.var .here) (Term.argsCons zeroTerm Term.argsNil))

/-- The theory requires the polynomial identity q(x)=f(x,0). -/
def theory : Theory.{0} := ⟨signature, Unit, fun _ => Law.equality quantityTerm mixAtZero⟩

/-- The Law `q(x) = f(x, 0)` adds no relation symbols to the theory used for Theorem 7.8. -/
instance : IsEmpty theory.signature.Rel := ⟨fun r => nomatch r⟩
/-- The Law uses only total terms, and the theory inherits the absence of partial operations
required by Theorem 7.8. -/
instance : IsEmpty theory.signature.Partial := ⟨fun p => nomatch p⟩

/-- The independent semantic operations satisfy the written Law on every algebra. -/
theorem natural_laws (S : Type) [CommRing S] [Algebra ℤ S] :
    theory.Holds (natural.toStructure S) := by
  intro name
  apply (Law.holds_equality_totalValue_iff quantityTerm mixAtZero _).2
  intro xs
  funext j
  change (xs .here 0) ^ 2 = (xs .here 0) ^ 2 + 0
  exact (add_zero _).symm

/-- This is an actual family of models, with the nontrivial Law proved independently. -/
def model : NaturalModel ℤ theory (fun _ => 1) := ⟨natural, natural_laws⟩

/-- The model's primitive state operation has the advertised nonlinear value. -/
theorem model_mix (S : Type) [CommRing S] [Algebra ℤ S] (x p : S) :
    ((model.evaluate S).obj.total .mix
      (Assignment.cons (fun _ => x) (Assignment.cons (fun _ => p) Assignment.empty))) 0 =
      x ^ 2 + p := rfl

/-- The observation is a separate primitive with a separate output sort. -/
theorem model_observe (S : Type) [CommRing S] [Algebra ℤ S] (x : S) :
    ((model.evaluate S).obj.total .observe
      (Assignment.cons (fun _ => x) Assignment.empty)) 0 = x ^ 2 := rfl

/-- Positive preservation instance: the actual model identity preserves every primitive. -/
def identityMap (S : Type) [CommRing S] [Algebra ℤ S] : model.evaluate S ⟶ model.evaluate S :=
  𝟙 _

/-- Doubling is independently a natural linear family on every integer algebra. -/
def doubling : NaturalLinearMap ℤ (Fin 1) (Fin 1) where
  app S _ _ := (2 : S) • LinearMap.id
  naturality f x j := by
    change f (2 * x j) = 2 * f (x j)
    rw [map_mul, map_ofNat]

/-- The natural linear family acts by the actual scalar doubling used below. -/
theorem doubling_apply (S : Type) [CommRing S] [Algebra ℤ S] (x : Fin 1 → S) (j : Fin 1) :
    doubling.app S x j = 2 * x j := rfl

/-- A linear doubling of the state cannot be the state component of any model arrow. -/
theorem no_doubling_modelMap :
    ¬ ∃ f : model.evaluate ℤ ⟶ model.evaluate ℤ,
      ∀ (x : Fin 1 → ℤ) (j : Fin 1), f.hom.onSort .state x j = 2 * x j := by
  rintro ⟨f, state⟩
  let xs : Assignment (model.evaluate ℤ).obj.carrier [.state] :=
    Assignment.cons (fun _ => 1) Assignment.empty
  have h := congrArg (fun x : Fin 1 → ℤ => x 0) (f.hom.quantity_comm () xs)
  change f.hom.onSort .state (fun _ => (1 : ℤ) ^ 2) 0 =
    (f.hom.onSort .state (fun _ => 1) 0) ^ 2 at h
  rw [state, state] at h
  exact (by decide : (2 : ℤ) ≠ 4) h

/-- Coefficient reduction is an actual model arrow, preserving the required Law. -/
def reductionModTwo : model.evaluate ℤ ⟶ model.evaluate (ZMod 2) :=
  NaturalModel.map model (Algebra.ofId ℤ (ZMod 2))

/-- Concrete carrier readout of the coefficient-change arrow. -/
theorem reductionModTwo_three :
    reductionModTwo.hom.onSort .state (fun _ => (3 : ℤ)) 0 = (1 : ZMod 2) := by
  change (algebraMap ℤ (ZMod 2)) (3 : ℤ) = (1 : ZMod 2)
  decide

end SHIGURE.PolynomialRealizations.ActualModelExamples
