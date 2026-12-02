import Formal.SHIGURE.Part3.SemanticChanges.WrittenStageInputs

/-!
# Reading the source syntax of an interpreted program

Construction 7.5 reads each original application by forming its literal operand forest
and invoking the named primitive. A strict binding evaluates its initializer before its
body. A body supported on the new variable can run directly on that value. Positive
formulas use their variable positions and the order of actual subobjects.
-/

open CategoryTheory

universe u v w t h d hp dp l

namespace SHIGURE.SemanticChanges.WrittenStage

open CanonicalPrimitive ActualPrimitivePredicate ProgramTerm

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable {r : StructureRule.{u,v,w,t,h,d} S C O} {B : O}
variable (M : Mode.{u,v,w,t,h,d,hp,dp} r B)
variable {Γ Δ Λ : List S.SortType} {s : S.SortType} {X : r.Ambient}

/-- Collect an ordered finite family only when every position has a value. -/
def collect {K : Type u} {A : K → Type l} : (Δ : List K) →
    (∀ {a}, Var Δ a → Option (A a)) → Option (Assignment A Δ)
  | [], _ => some .empty
  | _ :: Δ, f => match f .here, collect Δ (fun i => f (.there i)) with
    | some a, some tail => some (.cons a tail)
    | _, _ => none

/-- Gathering the complete family returns that assignment with all positions intact. -/
theorem collect_some {K : Type u} {A : K → Type l} {Δ : List K} (v : Assignment A Δ) :
    collect Δ (fun i => some (v i)) = some v := by
  induction Δ with
  | nil => exact congrArg some (Assignment.eq_empty v).symm
  | cons s Δ ih =>
    change (match some v.head, collect Δ (fun i => some (v.tail i)) with
      | some a, some b => some (Assignment.cons a b) | _, _ => none) = _
    rw [ih v.tail]
    exact congrArg some (Assignment.cons_head_tail v)

/-- An occurrence can be unavailable in a smaller input, for example in a binder-only body. -/
abbrev Positions {K : Type u} (Γ Λ : List K) := ∀ {a}, Var Γ a → Option (Var Λ a)

/-- Retain the distinguished new binder when extending a partial placement of positions. -/
def Positions.lift {K : Type u} {Γ Λ : List K} (ρ : Positions Γ Λ) (a : K) : Positions (a :: Γ) (a :: Λ)
  | _, .here => some .here
  | _, .there i => (ρ i).map .there

/-- The local input of a body that reads just its new binder. -/
def boundPosition {K : Type u} {Γ : List K} {a : K} : Positions (a :: Γ) [a]
  | _, .here => some .here
  | _, .there _ => none

/-- Re-express the original syntax on a smaller input exactly when all its variables are available. -/
def placeTerm : {Γ : List S.SortType} → {s : S.SortType} → Term S Γ s →
    {Λ : List S.SortType} → Positions Γ Λ → Option (Term S Λ s)
  | _, _, .var i, _, ρ => (ρ i).map .var
  | _, _, .app op args, _, ρ => (collect _ (fun i => placeTerm (args i) (@ρ))).map
      (fun a => .app op (fun i => a i))
  | _, _, .letBind v b, _, ρ => match placeTerm v (@ρ), placeTerm b (@Positions.lift _ _ _ (@ρ) _) with
    | some v', some b' => some (.letBind v' b')
    | _, _ => none

/-- Recognize a literal variable before considering other operand constructions. -/
def asVariable {a : S.SortType} : Term S Γ a → Option (Var Γ a)
  | .var i => some i
  | .app .. => none
  | .letBind .. => none

/-- A coordinate calculation uses only the actual output coordinates named by this profile. -/
noncomputable def coordinateOperands (Δ : List S.SortType)
    (children : ∀ {a}, Var Δ a → Option (StageValue X (Carrier r B a))) :
    Option (StageValue X (Input r B Δ)) := by
  classical
  let target := View.actual r B Δ
  match collect Δ (fun i => readPosition M target i), collect Δ (@children) with
  | some π, some p =>
    let coord (i : (a : S.SortType) × Var Δ a) := π i.2
    if h : ∀ {U : r.Ambient} {a b : U ⟶ Input r B Δ}, (∀ i, a ≫ coord i = b ≫ coord i) → a = b then
      exact some (tuple (fun i => p i.2) coord (@h))
    else exact none
  | _, _ => exact none

/-- A singleton operand is its child followed by the inverse unary coordinate. At
higher arity the monoidal evaluation consumes distinct literal occurrence blocks. -/
noncomputable def linearOperands (e : View r B Γ X) : (Δ : List S.SortType) →
    Assignment (Term S Γ) Δ → (∀ {a}, Var Δ a → Option (StageValue X (Carrier r B a))) →
    Option (StageValue X (Input r B Δ))
  | [a], _, p => (p .here).map (fun v => v.comp (StageValue.ofTotal ((r.unaryIso a).inv.app (r.carrier B))))
  | _, ts, _ => match Intrinsic.operandWord M.structural ts with
    | some f => (e.descend f).map StageValue.ofTotal
    | none => none

/-- The specified coordinate convention uses its actual tuple on every profile
where the requisite coordinates are available. -/
noncomputable def nonvariableOperands (e : View r B Γ X) (Δ : List S.SortType)
    (ts : Assignment (Term S Γ) Δ) (p : ∀ {a}, Var Δ a → Option (StageValue X (Carrier r B a))) :
    Option (StageValue X (Input r B Δ)) :=
  match M.coordinates with
  | some _ => coordinateOperands M (X := X) Δ (@p) <|> linearOperands M e Δ ts (@p)
  | none => linearOperands M e Δ ts (@p) <|> coordinateOperands M (X := X) Δ (@p)

/-- Pack the original list as one computation, so the identity forest needs no projections. -/
noncomputable def operands (e : View r B Γ X) (ts : Assignment (Term S Γ) Δ)
    (children : ∀ {a}, Var Δ a → Option (StageValue X (Carrier r B a))) :
    Option (StageValue X (Input r B Δ)) :=
  match collect Δ (fun i => asVariable (ts i)) with
  | some ρ => (wire M e (fun i => ρ i)).map StageValue.ofTotal
  | none => nonvariableOperands M e Δ ts (@children)

/-- Retain the original input when the standard extended profile supplies a genuine projection to it. -/
noncomputable def binderTail (e : View r B Γ X) (a : S.SortType) : Option (Input r B (a :: Γ) ⟶ X) :=
  match wire M (View.actual r B (a :: Γ)) (fun i : Var Γ _ => Var.there i),
      (View.actual r B Γ).descend e.word with
  | some projection, some base => some (projection ≫ base)
  | _, _ => none

/-- The extended-context alternative for a strict binder uses only its own head and tail readouts. -/
noncomputable def boundOperands (e : View r B Γ X) (a : S.SortType) (init : StageValue X (Carrier r B a))
    (body : StageValue (Input r B (a :: Γ)) (Carrier r B s)) : Option (StageValue X (Carrier r B s)) := by
  classical
  match readPosition M (View.actual r B (a :: Γ)) (.here : Var (a :: Γ) a), binderTail M e a with
  | some head, some tail =>
    if h : ∀ {U : r.Ambient} {f g : U ⟶ Input r B (a :: Γ)},
        f ≫ head = g ≫ head → f ≫ tail = g ≫ tail → f = g then
      exact some (strictBind init body head tail (@h))
    else exact none
  | _, _ => exact none

/-- Structural recursion on the actual written term. The position parameter lets a
binder-only body run on its singleton block without copying or discarding an ambient object. -/
noncomputable def foldTermAt : {Γ : List S.SortType} → {s : S.SortType} → (t : Term S Γ s) →
    {Λ : List S.SortType} → {X : r.Ambient} → Positions Γ Λ → View r B Λ X → Option (StageValue X (Carrier r B s))
  | _, _, .var i, _, _, ρ, e => match ρ i with
    | some j => (readPosition M e j).map StageValue.ofTotal
    | none => none
  | _, _, .app op args, _, _, ρ, e => match collect _ (fun i => placeTerm (args i) (@ρ)) with
    | some ts => (operands M e ts (fun i => foldTermAt (args i) (@ρ) e)).map (·.comp (primitive r B op))
    | none => none
  | _, _, @Term.letBind _ _ a _ init body, _, _, ρ, e => match foldTermAt init (@ρ) e with
    | none => none
    | some v =>
      let unaryBody := (foldTermAt body (@boundPosition _ _ a) (View.actual r B [a])).map
        (fun b => (v.comp (StageValue.ofTotal ((r.unaryIso a).inv.app (r.carrier B)))).comp b)
      let fullBody := match foldTermAt body (@Positions.lift _ _ _ (@ρ) a) (View.actual r B _) with
        | some b => boundOperands M e a v b
        | none => none
      match M.coordinates with
      | some _ => fullBody <|> unaryBody
      | none => unaryBody <|> fullBody

/-- Evaluate the original term at the specified source or target input with every position available. -/
noncomputable def foldTerm (t : Term S Γ s) (e : View r B Γ X) : Option (StageValue X (Carrier r B s)) :=
  foldTermAt M t (fun i => some i) e

/-- Read an atomic formula at its actual written variable positions. -/
noncomputable def foldAtom (a : Atomic S Γ) (e : View r B Γ X) : Option (Sieve X) :=
  match a with
  | .eq i j => match readPosition M e i, readPosition M e j with
    | some f, some g => some (equalizerSieve f g)
    | _, _ => none
  | .rel j pos => (wire M e (@pos)).map ((StageValue.monoSieve (r.relation B j)).pullback ·)
  | .domain j pos => (wire M e (@pos)).map ((StageValue.monoSieve (r.domain B j)).pullback ·)
  | .graph op pos i => match wire M e (@pos), readPosition M e i with
    | some args, some out => some (graphSieve (primitive r B op) args out)
    | _, _ => none

/-- The six original formula constructors compute actual inverse images, subobject
meets and joins, and the subobject image of the actual binding projection. -/
noncomputable def foldFormula : {Γ : List S.SortType} → Formula S Γ →
    {X : r.Ambient} → View r B Γ X → Option (Sieve X)
  | _, .atom a, _, e => foldAtom M a e
  | _, .truth, _, _ => some ⊤
  | _, .falsehood, _, _ => some (subobjectHull ⊥)
  | _, .conj p q, _, e => match foldFormula p e, foldFormula q e with
    | some a, some b => some (a ⊓ b)
    | _, _ => none
  | _, .disj p q, _, e => match foldFormula p e, foldFormula q e with
    | some a, some b => some (subobjectHull (a ⊔ b))
    | _, _ => none
  | Γ, @Formula.ex _ _ s p, _, e => match foldFormula p (View.actual r B (s :: Γ)), binderTail M e s with
    | some a, some g => some (subobjectHull (Sieve.pushforward g a))
    | _, _ => none

end SHIGURE.SemanticChanges.WrittenStage
