import Formal.SHIGURE.Part1.StructureCategory
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.CategoryTheory.Category.Preorder

/-! # Unary operation congruences and future observations

Chapter 9.1 uses arbitrary small state, operation, and observation sets, including
empty sets. The observation sort is fixed by every semantic arrow.

## Implementation notes

Congruences extend mathlib `Setoid`; their infima are intersections. Joins are
obtained from those infima, rather than confusing union with congruence closure.
The separate two-sort interpretation connects these elementary systems to the
Part 1 structure category. Lists are written in execution order.
-/

universe u

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory

/-- Definition 9.1: named total unary operations and one fixed observation sort. -/
structure UnarySystem (E O : Type u) where
  /-- States need not be inhabited or finite. -/
  State : Type u
  /-- The named primitive actions. -/
  operation : E → State → State
  /-- The current readout. -/
  observe : State → O

namespace UnarySystem

variable {E O : Type u}

/-- A semantic arrow preserves operations and the fixed observation values. -/
@[ext]
structure Hom (A B : UnarySystem E O) where
  /-- The actual state function. -/
  toFun : A.State → B.State
  /-- Every named operation is preserved. -/
  operation_comm (e : E) (x : A.State) : toFun (A.operation e x) = B.operation e (toFun x)
  /-- The observation sort is fixed pointwise. -/
  observe_comm (x : A.State) : B.observe (toFun x) = A.observe x

/-- Chapter 9.2's semantic category, with noninvertible state maps. -/
instance category : Category (UnarySystem E O) where
  Hom := Hom
  id A := ⟨id, fun _ _ => rfl, fun _ => rfl⟩
  comp f g :=
    { toFun := g.toFun ∘ f.toFun
      operation_comm := fun e x => by
        simp only [Function.comp_apply, f.operation_comm, g.operation_comm]
      observe_comm := fun x => (g.observe_comm _).trans (f.observe_comm x) }
  id_comp := by intros; apply Hom.ext; rfl
  comp_id := by intros; apply Hom.ext; rfl
  assoc := by intros; apply Hom.ext; rfl

/-- This evaluation rule for §9.2 reduces an identity comparison to the identity function on the
given state set. -/
@[simp] theorem id_toFun (A : UnarySystem E O) (x : A.State) :
    (𝟙 A : Hom A A).toFun x = x := rfl

/-- Composition is composition of the underlying state functions. -/
@[simp] theorem comp_toFun {A B C : UnarySystem E O} (f : A ⟶ B) (g : B ⟶ C)
    (x : A.State) : (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- The inverse function of a bijective semantic map still commutes with all operations. -/
theorem inverse_operation {A B : UnarySystem E O} (f : A ⟶ B)
    (hf : Function.Bijective f.toFun) (e : E) (y : B.State) :
    (Equiv.ofBijective f.toFun hf).symm (B.operation e y) =
      A.operation e ((Equiv.ofBijective f.toFun hf).symm y) := by
  apply hf.1
  have hy : f.toFun ((Equiv.ofBijective f.toFun hf).symm y) = y :=
    (Equiv.ofBijective f.toFun hf).apply_symm_apply y
  calc
    f.toFun ((Equiv.ofBijective f.toFun hf).symm (B.operation e y)) =
      B.operation e y := (Equiv.ofBijective f.toFun hf).apply_symm_apply _
    _ = f.toFun (A.operation e ((Equiv.ofBijective f.toFun hf).symm y)) := by
      rw [f.operation_comm, hy]

/-- The inverse function of a bijective semantic map also preserves the fixed observations. -/
theorem inverse_observe {A B : UnarySystem E O} (f : A ⟶ B)
    (hf : Function.Bijective f.toFun) (y : B.State) :
    A.observe ((Equiv.ofBijective f.toFun hf).symm y) = B.observe y := by
  have hy : f.toFun ((Equiv.ofBijective f.toFun hf).symm y) = y :=
    (Equiv.ofBijective f.toFun hf).apply_symm_apply y
  exact (f.observe_comm _).symm.trans (congrArg B.observe hy)

/-- Bijective semantic arrows give actual category isomorphisms. -/
noncomputable def isoOfBijective {A B : UnarySystem E O} (f : A ⟶ B)
    (hf : Function.Bijective f.toFun) : A ≅ B where
  hom := f
  inv :=
    { toFun := (Equiv.ofBijective f.toFun hf).symm
      operation_comm := inverse_operation f hf
      observe_comm := inverse_observe f hf }
  hom_inv_id := by
    apply Hom.ext
    exact funext (Equiv.ofBijective f.toFun hf).symm_apply_apply
  inv_hom_id := by
    apply Hom.ext
    exact funext (Equiv.ofBijective f.toFun hf).apply_symm_apply

/-- Definition 9.1: act by a finite list in execution order. -/
def word (A : UnarySystem E O) : List E → A.State → A.State
  | [], x => x
  | e :: w, x => word A w (A.operation e x)

/-- The empty word acts as the identity, including on an empty state type. -/
@[simp] theorem word_nil (A : UnarySystem E O) (x : A.State) : A.word [] x = x := rfl

/-- Prepending an operation executes it before the remaining word. -/
@[simp] theorem word_cons (A : UnarySystem E O) (e : E) (w : List E) (x : A.State) :
    A.word (e :: w) x = A.word w (A.operation e x) := rfl

/-- Word concatenation corresponds to composition in execution order. -/
theorem word_append (A : UnarySystem E O) (v w : List E) (x : A.State) :
    A.word (v ++ w) x = A.word w (A.word v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons e v ih => exact ih _

/-- For Theorem 9.5, induction extends commutation with each named operation to the words whose Laws
descend to quotients. -/
theorem Hom.word_comm {A B : UnarySystem E O} (f : A ⟶ B) (w : List E) (x : A.State) :
    f.toFun (A.word w x) = B.word w (f.toFun x) := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => simpa only [word_cons, f.operation_comm] using ih (A.operation e x)

/-- The two sorts used to compare Chapter 9 with Part 1. -/
inductive UnarySort : Type u where
  /-- The variable state sort. -/
  | state
  /-- The fixed observation sort. -/
  | observation

/-- The Chapter 9 two-sort vocabulary in Part 1's signature type. -/
def signature (E : Type u) : SHIGURE.Signature.{u} where
  SortType := UnarySort
  Total := E ⊕ Unit
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity f := ⟨[UnarySort.state], match f with | .inl _ => .state | .inr _ => .observation⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The actual Part 1 interpretation of a named unary system. -/
def toStructure (A : UnarySystem E O) : SHIGURE.Structure (signature E) where
  carrier s := match s with | .state => A.State | .observation => O
  total f xs := match f with
    | .inl e => A.operation e (xs .here)
    | .inr _ => A.observe (xs .here)
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity q := nomatch q

/-- A unary-system arrow is a Part 1 structure map fixing observation values. -/
def Hom.toStructureMap {A B : UnarySystem E O} (f : A ⟶ B) :
    SHIGURE.StructureMap A.toStructure B.toStructure where
  onSort s := match s with | .state => f.toFun | .observation => id
  total_comm op xs := by
    cases op with
    | inl e => exact f.operation_comm e (xs .here)
    | inr v => exact (f.observe_comm (xs .here)).symm
  relation_mem r := nomatch r
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  quantity_comm q := nomatch q

/-- All Part 1 maps with identity observation component arise from semantic arrows. -/
theorem structureMap_correspondence (A B : UnarySystem E O) :
    Function.Bijective (fun f : A ⟶ B =>
      (⟨f.toStructureMap, fun _ => rfl⟩ :
        { h : SHIGURE.StructureMap A.toStructure B.toStructure //
          ∀ o : O, h.onSort .observation o = o })) := by
  constructor
  · intro f g h
    apply Hom.ext
    exact funext fun x => congrArg (fun k => k.val.onSort .state x) h
  · rintro ⟨h, ho⟩
    let f : A ⟶ B :=
      { toFun := h.onSort .state
        operation_comm := fun e x => h.total_comm (.inl e) (SHIGURE.Assignment.cons x SHIGURE.Assignment.empty)
        observe_comm := fun x => (h.total_comm (.inr ()) (SHIGURE.Assignment.cons x SHIGURE.Assignment.empty)).symm.trans
          (ho (A.observe x)) }
    refine ⟨f, Subtype.ext (SHIGURE.StructureMap.ext ?_)⟩
    intro s x
    cases s with
    | state => rfl
    | observation => exact (ho x).symm

end UnarySystem

variable {E O : Type u} (A : UnarySystem E O)

/-- Definition 9.1: a mathlib setoid stable under each primitive operation. -/
@[ext]
structure OperationCongruence where
  /-- The underlying equivalence relation. -/
  toSetoid : Setoid A.State
  /-- Stability is precisely the primitive operation condition from the text. -/
  stable (e : E) {x y : A.State} : toSetoid x y → toSetoid (A.operation e x) (A.operation e y)

namespace OperationCongruence

variable {A}

/-- This coercion exposes the setoid relation for the pairwise inclusion tests of Definition 9.1. -/
instance : CoeFun (OperationCongruence A) (fun _ => A.State → A.State → Prop) :=
  ⟨fun θ => θ.toSetoid⟩

/-- Congruence order is inclusion of the underlying mathlib setoids. -/
instance : PartialOrder (OperationCongruence A) :=
  PartialOrder.lift OperationCongruence.toSetoid (by
    intro a b h
    exact OperationCongruence.ext h)

/-- Arbitrary infima are intersections, including the empty intersection. -/
instance : InfSet (OperationCongruence A) where
  sInf C :=
    { toSetoid := sInf (OperationCongruence.toSetoid '' C)
      stable := by
        intro e x y h θ hθ
        rcases hθ with ⟨γ, hγ, rfl⟩
        exact γ.stable e (h γ.toSetoid ⟨γ, hγ, rfl⟩) }

/-- Intersections are greatest lower bounds; this is the lattice construction API. -/
theorem isGLB_sInf (C : Set (OperationCongruence A)) : IsGLB C (sInf C) := by
  constructor
  · intro θ hθ x y h
    exact h θ.toSetoid ⟨θ, hθ, rfl⟩
  · intro θ hθ x y h r hr
    rcases hr with ⟨γ, hγ, rfl⟩
    exact hθ hγ h

/-- Definition 9.1's complete lattice, built from intersection infima. -/
instance : CompleteLattice (OperationCongruence A) :=
  completeLatticeOfInf (OperationCongruence A) isGLB_sInf

/-- Inclusion can be checked pointwise on related states. -/
theorem le_iff {θ φ : OperationCongruence A} :
    θ ≤ φ ↔ ∀ x y, θ x y → φ x y := Iff.rfl

/-- For the lattice in Definition 9.1, setoid extensionality reduces equality proofs to checking
each pair in both directions. -/
theorem ext_rel {θ φ : OperationCongruence A} (h : ∀ x y, θ x y ↔ φ x y) : θ = φ := by
  apply OperationCongruence.ext
  exact Setoid.ext h

/-- Equality is stable under every operation, giving the pairwise test for the empty join in
Definition 9.1. -/
theorem bot_iff (x y : A.State) : (⊥ : OperationCongruence A) x y ↔ x = y := by
  constructor
  · intro h
    let δ : OperationCongruence A :=
      { toSetoid := ⊥
        stable := fun _ _ _ h => congrArg _ h }
    exact (show (⊥ : OperationCongruence A) ≤ δ from bot_le) h
  · rintro rfl
    exact (⊥ : OperationCongruence A).toSetoid.refl' x

/-- The empty intersection in Definition 9.1 admits every pair, as needed to test the universal
relation in Example 9.3. -/
theorem top_iff (x y : A.State) : (⊤ : OperationCongruence A) x y ↔ True := by
  constructor
  · intro _; trivial
  · intro _ r hr
    rcases hr with ⟨θ, hθ, _⟩
    exact False.elim hθ

/-- Every congruence is stable under every finite word. -/
theorem word_stable (θ : OperationCongruence A) (w : List E) {x y : A.State}
    (h : θ x y) : θ (A.word w x) (A.word w y) := by
  induction w generalizing x y with
  | nil => exact h
  | cons e w ih => exact ih (θ.stable e h)

end OperationCongruence

/-- Definition 9.1: the intersection of all operation congruences containing the requirement. -/
def generated (R : A.State → A.State → Prop) : OperationCongruence A :=
  sInf { θ | ∀ x y, R x y → θ x y }

/-- Proposition 9.2: the generated relation is the least congruence containing the input. -/
theorem generated_le_iff (R : A.State → A.State → Prop) (θ : OperationCongruence A) :
    generated A R ≤ θ ↔ ∀ x y, R x y → θ x y := by
  constructor
  · intro h x y hr
    apply h
    intro r hr'
    rcases hr' with ⟨φ, hφ, rfl⟩
    exact hφ x y hr
  · intro h
    exact sInf_le h

/-- Every requirement pair belongs to its generated congruence. -/
theorem requirement_le_generated (R : A.State → A.State → Prop) (x y : A.State)
    (h : R x y) : generated A R x y := by
  intro r hr
  rcases hr with ⟨θ, hθ, rfl⟩
  exact hθ x y h

/-- Equation (9.1): future observations over all finite words, including the empty one. -/
def observationCongruence : OperationCongruence A where
  toSetoid :=
    { r := fun x y => ∀ w : List E, A.observe (A.word w x) = A.observe (A.word w y)
      iseqv := ⟨fun _ _ => rfl, fun h w => (h w).symm,
        fun h k w => (h w).trans (k w)⟩ }
  stable := by
    intro e x y h w
    exact h (e :: w)

/-- The all-word characterization exposes the mathematical observation relation. -/
theorem observationCongruence_iff (x y : A.State) :
    observationCongruence A x y ↔
      ∀ w : List E, A.observe (A.word w x) = A.observe (A.word w y) := Iff.rfl

/-- Proposition 9.2: future observations give the largest observation-preserving congruence. -/
theorem le_observationCongruence_iff (θ : OperationCongruence A) :
    θ ≤ observationCongruence A ↔ θ.toSetoid ≤ Setoid.ker A.observe := by
  constructor
  · intro h x y hxy
    exact h hxy []
  · intro h x y hxy w
    exact h (θ.word_stable w hxy)

/-- Proposition 9.6: closure of a union is the join of the individual closures. -/
theorem generated_union {I : Type u} (R : I → A.State → A.State → Prop) :
    generated A (fun x y => ∃ i, R i x y) = ⨆ i, generated A (R i) := by
  apply le_antisymm
  · apply (generated_le_iff A _ _).2
    rintro x y ⟨i, h⟩
    exact (le_iSup (fun i => generated A (R i)) i)
      (requirement_le_generated A (R i) x y h)
  · apply iSup_le
    intro i
    apply (generated_le_iff A _ _).2
    intro x y h
    exact requirement_le_generated A _ x y ⟨i, h⟩

/-- Proposition 9.6: jointly repairable requirements are precisely componentwise repairable ones. -/
theorem generated_union_le_observation_iff {I : Type u}
    (R : I → A.State → A.State → Prop) :
    generated A (fun x y => ∃ i, R i x y) ≤ observationCongruence A ↔
      ∀ i, generated A (R i) ≤ observationCongruence A := by
  rw [generated_union, iSup_le_iff]

/-- Proposition 9.6: the empty requirement generates equality. -/
theorem generated_empty : generated A (fun _ _ => False) = ⊥ := by
  apply le_antisymm
  · apply (generated_le_iff A _ _).2
    intro _ _ h
    exact h.elim
  · exact bot_le



end SHIGURE.QuotientsSymmetry
