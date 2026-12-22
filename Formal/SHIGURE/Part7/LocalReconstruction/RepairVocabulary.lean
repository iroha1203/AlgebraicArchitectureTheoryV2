import Formal.SHIGURE.Part4.Ariadne.FromActionData
import Formal.SHIGURE.Part1.Laws

/-! # The native vocabulary of the action model (Proposition 11.5a)

## Implementation notes

Each external element names a unary symbol. In this way a homomorphism
must use the same group element at both ends. There is no extra sort
on which a homomorphism could move a coefficient. The arrows of the
underlying quiver give the other unary symbols, even for loops or
parallel edges. Universe lifts permit arbitrary kernel and vertex sizes
in the single-universe language of Chapter 1.
-/

noncomputable section

universe u v w t i j m n s r

namespace SHIGURE.Reconstruction.RepairRule.Native

open CategoryTheory Quiver Ariadne

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}

/-- Names for the external actions and the named edge maps of this frame. -/
inductive Symbol (H : Frame K R) : Type (max u v t s) where
  /-- Translation by one specified element at a vertex. -/
  | shift (v : V) (g : R.A v)
  /-- The operation at one named edge. -/
  | step (e : Edge V)

/-- Input vertex of a primitive symbol. -/
def Symbol.source : Symbol H → V
  | .shift x _ => x
  | .step e => e.1

/-- Output vertex of a primitive symbol. -/
def Symbol.target : Symbol H → V
  | .shift x _ => x
  | .step e => e.2.1

/-- One active sort per vertex. All operations are total and unary. -/
def signature (H : Frame K R) : Signature.{max u v t s} where
  SortType := ULift.{max v t s} V
  Total := Symbol H
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity f := ⟨[⟨f.source⟩], ⟨f.target⟩⟩
  relInputs x := nomatch x
  partialArity x := nomatch x
  quantityArity x := nomatch x

/-- Total terms can be evaluated without a domain witness in this vocabulary. -/
instance noPartial : IsEmpty (signature H).Partial := ⟨fun p => nomatch p⟩

/-- The sort naming a particular vertex of the tower. -/
def sort (H : Frame K R) (x : V) : (signature H).SortType := ⟨x⟩

/-- Unary terms allow path substitution without choosing an ordering of vertices. -/
abbrev Word (H : Frame K R) (x y : V) := Term (signature H) [sort H x] (sort H y)

/-- The input of a composite path operation. -/
def input (H : Frame K R) (x : V) : Word H x x := .var .here

/-- Apply the given unary symbol to the result of a word. -/
def apply (f : Symbol H) {x : V} (a : Word H x f.source) : Word H x f.target :=
  Term.app (sig := signature H) (.total f) (Term.argsCons a Term.argsNil)

/-- The actual operation, before the equivariance and face tests. -/
def execute (A : ActionData.{u,v,w,t,i,j,m,n,t} R) :
    (f : Symbol H) → A.carrier f.source → A.carrier f.target
  | .shift x g => (A.action x).vadd g
  | .step e => A.op e

/-- Interpret the entire signature on the active sorts. -/
def raw (H : Frame K R) (A : ActionData.{u,v,w,t,i,j,m,n,t} R) : Structure (signature H) where
  carrier i := ULift.{max u v s} (A.carrier i.down)
  total f a := ⟨execute A f a.head.down⟩
  relation x := nomatch x
  partialDomain x := nomatch x
  partialValue x := nomatch x
  quantity x := nomatch x

variable (A : ActionData.{u,v,w,t,i,j,m,n,t} R) {x y : V}

/-- Read one active variable as a Chapter 1 assignment. -/
def assign (H : Frame K R) (A : ActionData.{u,v,w,t,i,j,m,n,t} R)
    {x : V} (b : A.carrier x) : Assignment (raw H A).carrier [sort H x] :=
  Assignment.cons ⟨b⟩ Assignment.empty

/-- Interpret a word at one element on its original carrier. -/
def value (a : Word H x y) (b : A.carrier x) : A.carrier y :=
  (a.totalValue (raw H A) (assign H A b)).down

/-- Input is the empty composite of unary symbols. -/
theorem value_input (H : Frame K R) (b : A.carrier x) :
    value A (input H x) b = b := rfl

/-- Composing words gives the primitive action on the preceding value. -/
theorem value_apply (f : Symbol H) (a : Word H x f.source) (b : A.carrier x) :
    value A (apply f a) b = execute A f (value A a b) := rfl

/-- The original edge is a single step in the native vocabulary. -/
theorem value_step (e : Edge V) (a : Word H x e.1) (b : A.carrier x) :
    value A (apply (.step e) a) b = A.op e (value A a b) := rfl

/-- The external action uses the actual kernel element labelling the symbol. -/
theorem value_shift (g : R.A y) (a : Word H x y) (b : A.carrier x) :
    value A (apply (.shift y g) a) b = (A.action y).vadd g (value A a b) := rfl

/-- Agreement on all actual inputs decides the corresponding native Law. -/
theorem equality_iff (a c : Word H x y) :
    (Law.equality a c).Holds (raw H A) ↔ ∀ b, value A a b = value A c b := by
  rw [Law.holds_equality_totalValue_iff]
  constructor
  · intro h b
    exact congrArg ULift.down (h (assign H A b))
  · intro h e
    have he : e = assign H A e.head.down := by
      apply Assignment.ext
      intro s i
      cases i with
      | here => rfl
      | there j => exact nomatch j
    rw [he]
    exact ULift.ext _ _ (h e.head.down)

end SHIGURE.Reconstruction.RepairRule.Native
