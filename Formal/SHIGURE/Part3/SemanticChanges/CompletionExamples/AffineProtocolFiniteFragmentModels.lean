import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolHomEquivalence
import Formal.SHIGURE.Part1.NameOnlyComposition
import Mathlib.Data.Fin.Basic

/-! # The actual finite state fragments of Example 7.11

## Implementation notes

The finite signature embeds in the original infinite signature. Its models
are native name reducts of the original structures, retaining all translations
and readouts at 0,...,N and precisely d_0,...,d_(N-1). Thus there are no unused
infinite state sorts whose arbitrary maps could enlarge the finite Hom set.
The fixed parameter and observation structure is the original fixed datum.
-/

universe u

namespace SHIGURE.SemanticChanges.AffineProtocol.FiniteFragment

open CategoryTheory

/-- The finite fragment has exactly its retained states and the two original fixed sorts. -/
inductive SortName (N : ℕ) : Type u
  | state (i : Fin (N + 1))
  | parameter
  | observation

/-- Retain every translation/readout and exactly the internal connecting operations. -/
inductive Symbol (N : ℕ) : Type u
  | zero
  | add
  | translate (i : Fin (N + 1))
  | down (i : Fin N)
  | read (i : Fin (N + 1))

/-- The actual original names and their ordered input profiles restricted to the finite fragment. -/
def signature (N : ℕ) : Signature.{u} where
  SortType := SortName N
  Total := Symbol N
  totalArity
    | .zero => ⟨[], .parameter⟩
    | .add => ⟨[.parameter, .parameter], .parameter⟩
    | .translate i => ⟨[.state i, .parameter], .state i⟩
    | .down i => ⟨[.state i.succ], .state i.castSucc⟩
    | .read i => ⟨[.state i], .observation⟩
  Rel := PEmpty
  relInputs e := nomatch e
  Partial := PEmpty
  partialArity e := nomatch e
  Quantity := PEmpty
  quantityArity e := nomatch e

/-- The retained sort keeps its exact original natural-number index. -/
def originalSort (N : ℕ) : SortName.{u} N → AffineProtocol.SortName.{u}
  | .state i => .state i.val
  | .parameter => .parameter
  | .observation => .observation

/-- The retained operation keeps its original name rather than a new execution index. -/
def originalSymbol (N : ℕ) : Symbol.{u} N → AffineProtocol.Symbol.{u}
  | .zero => .zero
  | .add => .add
  | .translate i => .translate i.val
  | .down i => .down i.val
  | .read i => .read i.val

/-- The native primitive-name embedding witnesses that this is the original finite sublanguage. -/
def names (N : ℕ) : SignatureNames (signature.{u} N) AffineProtocol.signature.{u} where
  onSort := originalSort N
  onTotal := originalSymbol N
  totalArity op := by cases op <;> rfl
  onRel e := nomatch e
  relInputs e := nomatch e
  onPartial e := nomatch e
  partialArity e := nomatch e
  onQuantity e := nomatch e
  quantityArity e := nomatch e

/-- The finite fragment has no partial symbols, just like the original protocol. -/
instance (N : ℕ) : IsEmpty (signature.{u} N).Partial := ⟨fun e => nomatch e⟩

/-- Example 7.11 finite syntax. The nullary shared symbol supplies the parameter for the zero
translation Law in every retained context. -/
def zeroTerm {N : ℕ} {Γ : List (SortName.{u} N)} : Term (signature N) Γ .parameter :=
  Term.app (sig := signature N) (Γ := Γ) (.total (Symbol.zero))
    (fun {s} (i : Var ([] : List (SortName N)) s) => nomatch i)

/-- Example 7.11 finite syntax. Apply the shared binary symbol to two parameter terms to express
composition of translations within the fragment. -/
def addTerm {N : ℕ} {Γ : List (SortName.{u} N)}
    (p q : Term (signature N) Γ .parameter) : Term (signature N) Γ .parameter :=
  Term.app (sig := signature N) (.total Symbol.add) (p.argsCons (q.argsCons Term.argsNil))

/-- The same original binary translation, at a retained state index. -/
def translateTerm {N : ℕ} (i : Fin (N + 1)) {Γ : List (SortName.{u} N)}
    (x : Term (signature N) Γ (.state i)) (p : Term (signature N) Γ .parameter) :
    Term (signature N) Γ (.state i) :=
  Term.app (sig := signature N) (.total (Symbol.translate i)) (x.argsCons (p.argsCons Term.argsNil))

/-- A retained connecting term has precisely its two adjacent original indices. -/
def downTerm {N : ℕ} (i : Fin N) {Γ : List (SortName.{u} N)}
    (x : Term (signature N) Γ (.state i.succ)) : Term (signature N) Γ (.state i.castSucc) :=
  Term.app (sig := signature N) (.total (Symbol.down i)) (x.argsCons Term.argsNil)

/-- Exactly the original Laws whose operations remain in the finite fragment. -/
inductive LawName (N : ℕ) : Type u
  | zero (i : Fin (N + 1))
  | addition (i : Fin (N + 1))
  | down (i : Fin N)

/-- The original three term equations at their retained typed indices. -/
def law (N : ℕ) : LawName.{u} N → Law (signature.{u} N)
  | .zero i => Law.equality (translateTerm i (Γ := [.state i]) (.var .here) zeroTerm) (.var .here)
  | .addition i =>
    let x : Term (signature N) [.state i, .parameter, .parameter] (.state i) := .var .here
    let p : Term (signature N) [.state i, .parameter, .parameter] .parameter := .var (.there .here)
    let q : Term (signature N) [.state i, .parameter, .parameter] .parameter := .var (.there (.there .here))
    Law.equality (translateTerm i x (addTerm p q)) (translateTerm i (translateTerm i x q) p)
  | .down i =>
    let x : Term (signature N) [.state i.succ, .parameter] (.state i.succ) := .var .here
    let p : Term (signature N) [.state i.succ, .parameter] .parameter := .var (.there .here)
    Law.equality (downTerm i (translateTerm i.succ x p))
      (translateTerm i.castSucc (downTerm i x) (addTerm p p))

/-- The finite Part I theory retains all the original applicable Law families. -/
def theory (N : ℕ) : Theory.{u} := ⟨signature N, LawName N, law N⟩

/-- The finite theory has the original empty partial vocabulary without an extra premise. -/
instance (N : ℕ) : IsEmpty (theory.{u} N).signature.Partial := ⟨fun e => nomatch e⟩

variable (R : Type u) [CommRing R]

/-- The actual finite structure is the native reduct of the original infinite structure. -/
def realization (a : ℕ → R) (N : ℕ) : Structure (signature.{u} N) :=
  (names N).restrict (AffineProtocol.realization R a)

/-- All retained Laws hold in the native finite reduct, with no equation on the omitted d_N. -/
theorem laws (a : ℕ → R) (N : ℕ) : (theory N).Holds (realization R a N) := by
  intro l
  cases l with
  | zero i =>
    apply (Law.holds_equality_totalValue_iff _ _ _).2
    intro xs
    let x : R := xs .here
    change (x + 0 : R) = x
    exact add_zero x
  | addition i =>
    apply (Law.holds_equality_totalValue_iff _ _ _).2
    intro xs
    let x : R := xs .here
    let p : R := xs (.there .here)
    let q : R := xs (.there (.there .here))
    change (x + (p + q) : R) = (x + q) + p
    exact add_left_comm x p q |>.trans (add_comm p (x + q))
  | down i =>
    apply (Law.holds_equality_totalValue_iff _ _ _).2
    intro xs
    let x : R := xs .here
    let p : R := xs (.there .here)
    change (2 * (x + p) + a i.val : R) = (2 * x + a i.val) + (p + p)
    ring

/-- The finite fragment uses native Part I models rather than a solution-only surrogate. -/
def model (a : ℕ → R) (N : ℕ) : Model (theory.{u} N) :=
  ⟨realization R a N, laws R a N⟩

/-- Include the original fixed parameter/observation reduct in the retained signature. -/
def fixedNames (N : ℕ) : Subsignature AffineProtocol.fixedSignature.{u} (signature.{u} N) := by
  let n : SignatureNames AffineProtocol.fixedSignature (signature N) := {
    onSort := fun s => match s with
      | .parameter => .parameter
      | .observation => .observation
    onTotal := fun s => match s with
      | .zero => .zero
      | .add => .add
    totalArity := fun s => by cases s <;> rfl
    onRel := fun e => nomatch e
    relInputs := fun e => nomatch e
    onPartial := fun e => nomatch e
    partialArity := fun e => nomatch e
    onQuantity := fun e => nomatch e
    quantityArity := fun e => nomatch e }
  refine ⟨n, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b same; cases a <;> cases b <;> cases same <;> rfl
  · intro a b same; cases a <;> cases b <;> cases same <;> rfl
  · intro e; exact nomatch e
  · intro e; exact nomatch e
  · intro e; exact nomatch e

/-- Typed primitive-name maps are determined by their five actual name functions. -/
private theorem names_ext {S T : Signature.{u}} (f g : SignatureNames S T)
    (sorts : f.onSort = g.onSort) (totals : f.onTotal = g.onTotal)
    (relations : f.onRel = g.onRel) (partials : f.onPartial = g.onPartial)
    (quantities : f.onQuantity = g.onQuantity) : f = g := by
  cases f
  cases g
  dsimp only at sorts totals relations partials quantities
  cases sorts
  cases totals
  cases relations
  cases partials
  cases quantities
  rfl

/-- The two native name restrictions retain exactly the original shared names. -/
private theorem fixed_names_comp (N : ℕ) :
    (names N).comp (fixedNames N).val = AffineProtocol.fixedNames.val := by
  apply names_ext
  · funext s; cases s <;> rfl
  · funext op; cases op <;> rfl
  · funext (e : AffineProtocol.fixedSignature.Rel); exact PEmpty.elim e
  · funext (e : AffineProtocol.fixedSignature.Partial); exact PEmpty.elim e
  · funext (e : AffineProtocol.fixedSignature.Quantity); exact PEmpty.elim e

/-- The finite fragment keeps the exact original shared datum, by composition of native restrictions. -/
theorem fixed_reduct (a : ℕ → R) (N : ℕ) :
    (fixedNames N).val.restrict (realization R a N) = AffineProtocol.fixedData R := by
  change (fixedNames N).val.restrict ((names N).restrict (AffineProtocol.realization R a)) = _
  rw [← SignatureNames.restrict_comp, fixed_names_comp]
  exact AffineProtocol.fixed_reduct R a

/-- The actual finite fixed model has precisely X_0,...,X_N and the original shared data. -/
def fixedModel (a : ℕ → R) (N : ℕ) :
    FixedModel (theory.{u} N) (fixedNames N) (AffineProtocol.fixedData R) :=
  ⟨model R a N, fixed_reduct R a N⟩

variable {R}

/-- The finite difference equations retain every internal edge and no omitted edge. -/
def IsSolution (N : ℕ) (a b : ℕ → R) (c : Fin (N + 1) → R) : Prop :=
  ∀ i : Fin N, c i.castSucc - 2 * c i.succ = b i.val - a i.val

/-- All finite solutions, including every possible terminal value. -/
abbrev Solutions (N : ℕ) (a b : ℕ → R) := {c : Fin (N + 1) → R // IsSolution N a b c}

/-- Every finite solution constructs a native arrow of the actual finite fixed models. -/
def fixedMap {N : ℕ} {a b : ℕ → R} (c : Solutions N a b) :
    fixedModel R a N ⟶ fixedModel R b N :=
  FixedModel.Hom.mk (ObjectProperty.homMk {
    onSort := fun s => match s with
      | .state i => fun x => let y : R := x; y + c.val i
      | .parameter => id
      | .observation => id
    total_comm := fun op xs => by
      cases op with
      | zero => rfl
      | add => rfl
      | translate i =>
        let x : R := xs .here
        let p : R := xs (.there .here)
        change ((x + p) + c.val i : R) = (x + c.val i) + p
        ring
      | down i =>
        let x : R := xs .here
        change ((2 * x + a i.val) + c.val i.castSucc : R) =
          2 * (x + c.val i.succ) + b i.val
        have h := c.property i
        linear_combination h
      | read i => rfl
    relation_mem := fun e => nomatch e
    partial_mem := fun e => nomatch e
    partial_comm := fun e => nomatch e
    quantity_comm := fun e => nomatch e }) (fun s x => by cases s <;> rfl)

/-- Typed scalar readout of each actual finite state component. -/
def stateValue {N : ℕ} {a b : ℕ → R}
    (f : fixedModel R a N ⟶ fixedModel R b N) (i : Fin (N + 1)) (x : R) : R :=
  (FixedModel.Hom.modelHom f).hom.onSort (.state i) x

/-- Every native finite arrow fixes the shared parameter. -/
theorem parameter_fixed {N : ℕ} {a b : ℕ → R}
    (f : fixedModel R a N ⟶ fixedModel R b N) (p : R) :
    (FixedModel.Hom.modelHom f).hom.onSort .parameter p = p :=
  FixedModel.Hom.fixes f AffineProtocol.FixedSort.parameter p

/-- Actual translation preservation forces the finite arrow's complete affine normal form. -/
theorem state_normalForm {N : ℕ} {a b : ℕ → R}
    (f : fixedModel R a N ⟶ fixedModel R b N) (i : Fin (N + 1)) (x : R) :
    stateValue f i x = x + stateValue f i 0 := by
  have h := (FixedModel.Hom.modelHom f).hom.total_comm (.translate i)
    (Assignment.cons (0 : R) (Assignment.cons x Assignment.empty))
  let p : R := (FixedModel.Hom.modelHom f).hom.onSort .parameter x
  have hp : p = x := parameter_fixed f x
  change stateValue f i (0 + x) = stateValue f i 0 + p at h
  rw [zero_add, hp] at h
  exact h.trans (add_comm _ _)

/-- Actual preservation of every retained d_i gives exactly the finite difference equations. -/
theorem extracted_solution {N : ℕ} {a b : ℕ → R}
    (f : fixedModel R a N ⟶ fixedModel R b N) :
    IsSolution N a b (fun i => stateValue f i 0) := by
  intro i
  have h := (FixedModel.Hom.modelHom f).hom.total_comm (.down i)
    (Assignment.cons (0 : R) Assignment.empty)
  change stateValue f i.castSucc (2 * 0 + a i.val) = 2 * stateValue f i.succ 0 + b i.val at h
  rw [mul_zero, zero_add, state_normalForm] at h
  linear_combination h

/-- The whole finite native Hom set is the set of all finite solutions, with both inverses. -/
def protocolHomEquiv {N : ℕ} {a b : ℕ → R} :
    (fixedModel R a N ⟶ fixedModel R b N) ≃ Solutions N a b where
  toFun f := ⟨fun i => stateValue f i 0, extracted_solution f⟩
  invFun := fixedMap
  left_inv f := by
    apply FixedModel.Hom.ext
    apply Model.hom_ext
    intro s x
    cases s with
    | state i =>
      let y : R := x
      change (y + stateValue f i 0 : R) = stateValue f i y
      exact (state_normalForm f i y).symm
    | parameter => exact (parameter_fixed f x).symm
    | observation => exact (FixedModel.Hom.fixes f AffineProtocol.FixedSort.observation x).symm
  right_inv c := by
    apply Subtype.ext
    funext i
    change (0 + c.val i : R) = c.val i
    exact zero_add _

/-- Restrict the original full solution sequence to precisely the retained states. -/
def restrictSolution {N : ℕ} {a b : ℕ → R} (c : AffineProtocol.Solutions a b) :
    Solutions N a b := ⟨fun i => c.val i.val, fun i => c.property i.val⟩

/-- Every original infinite arrow restricts to the same actual state maps on the finite native reduct. -/
def restrictHom (N : ℕ) {a b : ℕ → R} (f : AffineProtocol.fixedModel R a ⟶ AffineProtocol.fixedModel R b) :
    fixedModel R a N ⟶ fixedModel R b N :=
  fixedMap (restrictSolution (AffineProtocol.protocolHomEquiv f))

/-- Restriction retains every original state value, not just a finite list of zero-input values. -/
theorem restrictHom_state (N : ℕ) {a b : ℕ → R}
    (f : AffineProtocol.fixedModel R a ⟶ AffineProtocol.fixedModel R b)
    (i : Fin (N + 1)) (x : R) :
    stateValue (restrictHom N f) i x = AffineProtocol.stateValue f i.val x :=
  (AffineProtocol.state_normalForm f i.val x).symm

end SHIGURE.SemanticChanges.AffineProtocol.FiniteFragment
