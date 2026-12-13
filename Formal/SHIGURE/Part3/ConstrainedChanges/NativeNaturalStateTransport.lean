import Formal.SHIGURE.Part1.OperationWords
import Formal.SHIGURE.Part3.ConstrainedChanges.NaturalStateTransport

/-! # Transport over actual families of Part I models

Proposition 8.18 uses every object and arrow of the coefficient category.
The operations below are the original unary primitives and their partial term
values. Generator naturality is derived from model arrows; it is never supplied
as an all-word preservation certificate. Reindexing by `Under.forget S` therefore
retains every algebra over S.

## Implementation notes

An interpreted target is read through the existing Part I pullback. Thus an
original word is evaluated by its actual translated term, including translations
containing strict binders, rather than by a newly selected target word.
-/

universe u b bh b' bh'

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeNaturalTransport

open CategoryTheory SHIGURE.SemanticChanges

variable {B : Type b} [Category.{bh} B] {S T : Theory.{u}}

/-- Use the unary operations of the given signature as edges for evaluating words in the model
families of Proposition 8.18. -/
local instance : Quiver.{u} S.signature.SortType := OperationWord.quiver S.signature

/-- Original model carriers form a state functor at each named sort. -/
def states (M : B ⥤ Model S) (s : S.signature.SortType) : B ⥤ Type u where
  obj b := (M.obj b).obj.carrier s
  map f := asHom ((M.map f).hom.onSort s)
  map_id b := by ext x; simpa only [M.map_id] using Model.id_apply (M.obj b) s x
  map_comp f g := by
    ext x
    simpa only [M.map_comp] using Model.comp_apply (M.map f) (M.map g) s x

/-- Primitive steps are the genuine one-operation words in the original model. -/
def family (M : B ⥤ Model S) : PartialSystemFamily B S.signature.SortType where
  State := states M
  step e b x := OperationWord.eval (Quiver.Hom.toPath e : OperationWord S.signature _ _) (M.obj b).obj x

/-- Original model-arrow preservation generates coefficient naturality of every step. -/
theorem naturalSteps (M : B ⥤ Model S) : (family M).NaturalSteps := by
  intro b c f s t e x hx
  let w : OperationWord S.signature s t := e.toPath
  exact ⟨w.domain_image_subset (M.map f).hom ⟨x, hx, rfl⟩,
    w.value_comm (M.map f).hom x hx⟩

/-- A singleton primitive word has exactly its written primitive graph. -/
private theorem single_evaluates {s : S.signature.SortType} (op : Operation S.signature)
    (unary : op.arity.inputs = [s]) (A : Structure S.signature)
    (x : A.carrier s) (y : A.carrier op.arity.output) :
    ((OperationWord.nil : OperationWord S.signature s s).snoc op unary).Evaluates A x y ↔
      A.Graph op (OperationWord.unaryInput unary x) y := by
  rw [OperationWord.evaluates_snoc_iff]
  constructor
  · rintro ⟨z, hz, h⟩
    exact ((OperationWord.evaluates_nil_iff A x z).1 hz) ▸ h
  · intro h
    exact ⟨x, (OperationWord.evaluates_nil_iff A x x).2 rfl, h⟩

/-- The adapter preserves the full partial value of each original Part I term. -/
theorem run_eq_eval (M : B ⥤ Model S) (b : B) {s t : S.signature.SortType}
    (w : OperationWord S.signature s t) (x : (M.obj b).obj.carrier s) :
    ((family M).fiberSystem b).run w x = OperationWord.eval w (M.obj b).obj x := by
  induction w with
  | nil =>
    apply Part.ext
    intro y
    rw [PartialSystem.run_nil, Part.mem_some_iff, OperationWord.mem_eval_iff,
      OperationWord.evaluates_nil_iff]
    exact eq_comm
  | cons w e ih =>
    cases e with
    | of op unary =>
      apply Part.ext
      intro y
      rw [PartialSystem.run_cons, ih, Part.mem_bind_iff, OperationWord.mem_eval_iff,
        OperationWord.evaluates_snoc_iff]
      apply exists_congr
      intro z
      change (z ∈ OperationWord.eval w (M.obj b).obj x ∧
        y ∈ ((OperationWord.nil : OperationWord S.signature _ _).snoc op unary).eval (M.obj b).obj z) ↔ _
      rw [OperationWord.mem_eval_iff, OperationWord.mem_eval_iff, single_evaluates]

/-- Reading the interpreted target evaluates exactly the original translated term. -/
theorem run_pullback_eq_translated (N : B ⥤ Model T) (i : Interpretation S T) (b : B)
    {s t : S.signature.SortType} (w : OperationWord S.signature s t)
    (x : (N.obj b).obj.carrier (i.onSort s)) :
    ((family (N ⋙ i.pullback)).fiberSystem b).run w x =
      w.translatedEval i (N.obj b).obj x :=
  (run_eq_eval (N ⋙ i.pullback) b w x).trans
    (w.eval_pullback_eq_translated i (N.obj b).obj (N.obj b).property x)

/-- A genuine natural family of interpreted model arrows supplies the state map h. -/
def semantic {M : B ⥤ Model S} {N : B ⥤ Model T} {i : Interpretation S T}
    (h : M ⟶ N ⋙ i.pullback) (s : S.signature.SortType) :
    states M s ⟶ states (N ⋙ i.pullback) s where
  app b := asHom ((h.app b).hom.onSort s)
  naturality {b c} f := by
    ext x
    exact congrArg (fun q => q.hom.onSort s x) (h.naturality f)

/-- Arbitrary natural lifts and their actual triangle equations produce the
existing natural transport; operation preservation is required only of h. -/
def transport {M : B ⥤ Model S} {N : B ⥤ Model T} {i : Interpretation S T}
    (h : M ⟶ N ⋙ i.pullback) (D : S.signature.SortType → B ⥤ Type u)
    (inc : ∀ s, D s ⟶ states (N ⋙ i.pullback) s)
    (m : ∀ s, D s ⟶ states M s) (hm : ∀ s, m s ≫ semantic h s = inc s) :
    NaturalTransport (WordTranslation.identity S.signature.SortType)
      (family M) (family (N ⋙ i.pullback)) D (semantic h) inc :=
  fun s => ⟨m s, hm s⟩

/-- The monic domain restriction enters the existing all-transports groupoid
and retains the exact supplied natural inclusion at every sort. -/
def stateTransport {M : B ⥤ Model S} {N : B ⥤ Model T} {i : Interpretation S T}
    (h : M ⟶ N ⋙ i.pullback) (D : S.signature.SortType → B ⥤ Type u)
    (inc : ∀ s, D s ⟶ states (N ⋙ i.pullback) s)
    (m : ∀ s, D s ⟶ states M s) (hm : ∀ s, m s ≫ semantic h s = inc s)
    (monic : ∀ s, Mono (inc s)) (s : S.signature.SortType) :
    StateTransportGroupoid (B ⥤ Type u) :=
  (transport h D inc m hm).asStateTransport _ _ _ _ _ _ monic s

/-- Coefficient restriction transports the original carrier functor on all objects. -/
theorem states_precompose {B' : Type b'} [Category.{bh'} B'] (M : B ⥤ Model S)
    (F : B' ⥤ B) (s : S.signature.SortType) : states (F ⋙ M) s = F ⋙ states M s := rfl

/-- Coefficient restriction keeps every original primitive partial value. -/
theorem family_precompose {B' : Type b'} [Category.{bh'} B'] (M : B ⥤ Model S)
    (F : B' ⥤ B) : family (F ⋙ M) = (family M).precompose F := rfl

end SHIGURE.ConstrainedChanges.NativeNaturalTransport
