import Formal.SHIGURE.Part3.QuotientsSymmetry.FinalBehavior
import Formal.SHIGURE.Part2.MinimalScheme.LinearLaws

/-!
# Written linear Laws on the observation quotient

Section 9.8 uses the full typed syntax of Setting 23.7. Every expression
commutes with the inclusion of the reachable realization and the projection
to its observation quotient. Injectivity at the target port and surjectivity
at the source port then transfer any written equation.
-/

noncomputable section

open CategoryTheory
open SHIGURE.MinimalScheme

namespace SHIGURE.FinalBehavior

universe u

variable {R k C : Type u} [CommRing R] [CommRing k] [Category.{u} C]
variable {E F J Q : C → Type u}
variable [∀ s, AddCommGroup (E s)] [∀ s, Module R (E s)]
variable [∀ s, AddCommGroup (F s)] [∀ s, Module R (F s)]
variable [∀ s, AddCommGroup (J s)] [∀ s, Module R (J s)]
variable [∀ s, AddCommGroup (Q s)] [∀ s, Module R (Q s)]

/-- The reachable linear realization of §9.8 restricts each state carrier
while keeping both fixed port families. -/
def reachableLinearRealization (A : LinearRealization (R := R) E J Q) :
    LinearRealization (R := R) (fun s => reachableSubmodule A s) J Q where
  act := reachableLinearAct A
  act_id s := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (A.act_id s) x.1)
  act_comp f g := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (A.act_comp f g) x.1)
  input := reachableLinearInput A
  observe s := (A.observe s).domRestrict (reachableSubmodule A s)

variable {p q : C → ℕ} {Op : C → C → Type u}

/-- Interpret the operation names of Setting 23.7 by their actual category
arrows, inputs and observations using Part II's written-expression evaluator. -/
abbrev LinearRealization.evaluateExpression
    (A : LinearRealization (R := R) E (fun s => Fin (p s) → R) (fun s => Fin (q s) → R))
    (path : ∀ {s t}, Op s t → (s ⟶ t)) (c : k →+* R) {a b : LinearPort C}
    (e : LinearExpression k Op a b) :
    moduleAtPort (fun s => ModuleCat.of R (E s)) p q a ⟶
      moduleAtPort (fun s => ModuleCat.of R (E s)) p q b :=
  evaluateLinearExpression (fun s => ModuleCat.of R (E s))
    { input := A.input, operation := fun e => A.act (path e) } A.observe c e

/-- Extend a map of state families by the identity at the fixed input and output ports of Setting 23.7. -/
private def portMap (p q : C → ℕ) (φ : ∀ s, E s →ₗ[R] F s) :
    ∀ a : LinearPort C, moduleAtPort (fun s => ModuleCat.of R (E s)) p q a →ₗ[R]
      moduleAtPort (fun s => ModuleCat.of R (F s)) p q a
  | .state s => φ s
  | .input _ => LinearMap.id
  | .output _ => LinearMap.id

/-- Commutation with inputs, operations and observations extends to every typed written expression. -/
private theorem expression_natural
    (A : LinearRealization (R := R) E (fun s => Fin (p s) → R) (fun s => Fin (q s) → R))
    (B : LinearRealization (R := R) F (fun s => Fin (p s) → R) (fun s => Fin (q s) → R))
    (φ : ∀ s, E s →ₗ[R] F s)
    (hi : ∀ s x, φ s (A.input s x) = B.input s x)
    (ha : ∀ {s t} (w : s ⟶ t) x, φ t (A.act w x) = B.act w (φ s x))
    (ho : ∀ s x, A.observe s x = B.observe s (φ s x))
    (path : ∀ {s t}, Op s t → (s ⟶ t)) (c : k →+* R)
    {a b : LinearPort C} (e : LinearExpression k Op a b) :
    ∀ x, portMap p q φ b ((A.evaluateExpression @path c e).hom x) =
      (B.evaluateExpression @path c e).hom (portMap p q φ a x) := by
  induction e with
  | zero => intro x; exact map_zero _
  | id a => intro x; rfl
  | input s => exact hi s
  | operation w => exact ha (path w)
  | observe s => exact ho s
  | add e f he hf =>
    intro x
    change portMap p q φ _ ((A.evaluateExpression @path c e).hom x +
      (A.evaluateExpression @path c f).hom x) = _ + _
    rw [map_add, he, hf]
  | smul r e he =>
    intro x
    change portMap p q φ _ (c r • (A.evaluateExpression @path c e).hom x) = c r • _
    rw [map_smul, he]
  | comp e f he hf =>
    intro x
    change portMap p q φ _ ((A.evaluateExpression @path c f).hom
      ((A.evaluateExpression @path c e).hom x)) = _
    rw [hf, he]
    rfl

/-- §9.8: every written Setting 23.7 Law satisfied on the original realization
descends to its observation quotient, at arbitrary input, state and output
endpoints and over the same coefficient homomorphism. -/
theorem quotientLinearRealization_preserves_law
    (A : LinearRealization (R := R) E (fun s => Fin (p s) → R) (fun s => Fin (q s) → R))
    (path : ∀ {s t}, Op s t → (s ⟶ t)) (c : k →+* R) (L : LinearLaw k Op)
    (h : A.evaluateExpression @path c L.left = A.evaluateExpression @path c L.right) :
    (quotientLinearRealization A).evaluateExpression @path c L.left =
      (quotientLinearRealization A).evaluateExpression @path c L.right := by
  let V := reachableLinearRealization A
  let D := quotientLinearRealization A
  let inc (s : C) := (reachableSubmodule A s).subtype
  let proj (s : C) := (LinearMap.ker (restrictedLinearBehavior A s)).mkQ
  have ni {a b : LinearPort C} (e : LinearExpression k Op a b) :=
    expression_natural V A inc (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) @path c e
  have np {a b : LinearPort C} (e : LinearExpression k Op a b) :=
    expression_natural V D proj (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) @path c e
  have hinj (a : LinearPort C) : Function.Injective (portMap p q inc a) := by
    cases a with
    | state s => exact Subtype.val_injective
    | input s => exact Function.injective_id
    | output s => exact Function.injective_id
  have hsurj (a : LinearPort C) : Function.Surjective (portMap p q proj a) := by
    cases a with
    | state s => exact Submodule.mkQ_surjective _
    | input s => exact Function.surjective_id
    | output s => exact Function.surjective_id
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := hsurj L.source z
  have hv : (V.evaluateExpression @path c L.left).hom x = (V.evaluateExpression @path c L.right).hom x := by
    apply hinj L.target
    rw [ni L.left, ni L.right, h]
  exact ((np L.left x).symm.trans (congrArg (portMap p q proj L.target) hv)).trans (np L.right x)

/-- §9.8: the same coefficient and path interpretations transfer an arbitrary
family of Setting 23.7 equations, with its original index type. -/
theorem quotientLinearRealization_preserves_presentation
    (A : LinearRealization (R := R) E (fun s => Fin (p s) → R) (fun s => Fin (q s) → R))
    (path : ∀ {s t}, Op s t → (s ⟶ t)) (c : k →+* R) (P : LinearLawPresentation k Op)
    (h : ∀ i : P.Index,
      A.evaluateExpression @path c (P.law i).left = A.evaluateExpression @path c (P.law i).right) :
    ∀ i : P.Index, (quotientLinearRealization A).evaluateExpression @path c (P.law i).left =
      (quotientLinearRealization A).evaluateExpression @path c (P.law i).right :=
  fun i => quotientLinearRealization_preserves_law A @path c (P.law i) (h i)

end SHIGURE.FinalBehavior
