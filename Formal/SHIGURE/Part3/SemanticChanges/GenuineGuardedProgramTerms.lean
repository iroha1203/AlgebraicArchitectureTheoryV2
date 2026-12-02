import Formal.SHIGURE.Part3.SemanticChanges.GenuineProgramTerms
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Ambient formation of written partial terms

Construction 7.5 evaluates the written partial term on its actual displayed
domain. Here the base partial operation is the given ambient arrow, and a
substitution or strict binding takes the pullback of the next domain. The
value on that pullback is the composite with the actual target value.

## Implementation notes

A term tuple used for ordinary substitution has to be total on that input:
capture-free substitution may discard an unused undefined variable. A strict
binder instead uses the domain of its initializer before entering the body.
For that binder only the selected context extension needs head and tail maps
separating its arrows and an extension of this initializer. The construction
does not assume Cartesian projections on all input objects.
-/

open CategoryTheory

universe u v w o h d hp dp

namespace SHIGURE.SemanticChanges.ProgramTerm

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type o}
variable {r : StructureRule.{u,v,w,o,h,d} S C O}
variable (tests : StructureInputPoints.{u,v,w,o,hp,dp,h,d} r) (B : O)
variable {Γ Δ : List S.SortType} {s a : S.SortType}

/-- The entire graph of an ambient partial arrow, at an arbitrary stage. -/
def StageGraph {D : Type*} [Category* D] {X Y Z : D} (m : MonoOver X)
    (v : (m : D) ⟶ Y) (x : Z ⟶ X) (y : Z ⟶ Y) : Prop :=
  ∃ k : Z ⟶ (m : D), k ≫ m.arrow = x ∧ k ≫ v = y

/-- Pulling back a partial arrow gives exactly its graph after substitution
at every stage, including stages outside the chosen family of probes. -/
theorem stageGraph_pullback_iff {D : Type*} [Category* D] {X Y V Z : D}
    (m : MonoOver Y) (v : (m : D) ⟶ V) (f : X ⟶ Y) (n : MonoOver X)
    (k : (n : D) ⟶ (m : D)) (pb : IsPullback n.arrow k f m.arrow) (x : Z ⟶ X) (y : Z ⟶ V) :
    StageGraph n (k ≫ v) x y ↔ StageGraph m v (x ≫ f) y := by
  constructor
  · rintro ⟨j, hj, hv⟩
    refine ⟨j ≫ k, ?_, ?_⟩
    · rw [Category.assoc, ← pb.w, ← Category.assoc, hj]
    · simpa only [Category.assoc] using hv
  · rintro ⟨j, hj, hv⟩
    obtain ⟨l, hl, hl'⟩ := pb.exists_lift x j hj.symm
    exact ⟨l, hl, by rw [← Category.assoc, hl', hv]⟩

/-- A typed substitution tuple determines one arrow on the whole input:
all original argument terms evaluate to the positions of its output tuple. -/
def RepresentsTuple (θ : Substitution S Δ Γ)
    (f : (r.input Γ).obj (r.carrier B) ⟶ (r.input Δ).obj (r.carrier B)) : Prop :=
  ∀ (P : tests.Probe) (e : Assignment (ProbeValue tests B P) Γ),
    ∃ xs : Assignment (ProbeValue tests B P) Δ,
      (∀ {b} (i : Var Δ b), evaluates tests B P (θ i) e (xs i)) ∧
        tuple tests B P e ≫ f = tuple tests B P xs

/-- All-stage substitution reads a unique ambient tuple map by detection on
the full source input and uniqueness of each written argument computation. -/
theorem representsTuple_unique (θ : Substitution S Δ Γ) {f g}
    (hf : RepresentsTuple tests B θ f) (hg : RepresentsTuple tests B θ g) : f = g := by
  apply tests.tuplePoint_ext Γ (r.carrier B)
  intro P p
  let e : Assignment (ProbeValue tests B P) Γ := ⟨fun {b} i => p ⟨b,i⟩⟩
  obtain ⟨xs, hx, hxf⟩ := hf P e
  obtain ⟨ys, hy, hyg⟩ := hg P e
  have he : xs = ys := Assignment.ext (fun i => evaluates_unique tests B P (θ i) e (hx i) (hy i))
  subst ys
  exact hxf.trans hyg.symm

/-- A displayed guard whose lifted tuples jointly determine arrows out of
its domain. This is one introduction rule for modes with detecting fibers. -/
def GuardDetects (m : MonoOver ((r.input Γ).obj (r.carrier B))) : Prop :=
  ∀ {Y : r.Ambient} {f g : (m : r.Ambient) ⟶ Y},
    (∀ (P : tests.Probe) (e : Assignment (ProbeValue tests B P) Γ)
      (k : tests.probe.obj P ⟶ (m : r.Ambient)),
      k ≫ m.arrow = tuple tests B P e → k ≫ f = k ≫ g) → f = g

/-- The represented probe graph determines its value on every point of a
detecting guard. The equality of domain lifts uses the same displayed mono. -/
theorem representsGuarded_unique (t : Term S Γ s) {m f g} (detect : GuardDetects tests B m)
    (hf : RepresentsGuarded tests B t m f) (hg : RepresentsGuarded tests B t m g) : f = g := by
  apply detect
  intro P e k hk
  have hy := (hf P e (k ≫ f)).2 ⟨k, hk, rfl⟩
  obtain ⟨j, hj, hv⟩ := (hg P e _).1 hy
  have he : j = k := (cancel_mono m.arrow).mp (hj.trans hk.symm)
  subst j
  exact hv.symm

/-- The licensed extension of a context by a strict initializer. The maps
to its head and tail separate arrows at every stage; these maps in turn are
fixed by their actual coordinate values on the chosen probes. -/
structure BinderWiring (m : MonoOver ((r.input Γ).obj (r.carrier B)))
    (v : (m : r.Ambient) ⟶ r.view.obj (r.carrier B a)) where
  /-- Select the newly bound coordinate in this context. -/
  head : (r.input (a :: Γ)).obj (r.carrier B) ⟶ r.view.obj (r.carrier B a)
  /-- Retain the old coordinates in this context. -/
  tail : (r.input (a :: Γ)).obj (r.carrier B) ⟶ (r.input Γ).obj (r.carrier B)
  /-- The head reads the value put at the new occurrence. -/
  head_tuple (P : tests.Probe) (x : ProbeValue tests B P a) (e : Assignment (ProbeValue tests B P) Γ) :
    tuple tests B P (.cons x e) ≫ head = x
  /-- The tail drops exactly the newly added occurrence. -/
  tail_tuple (P : tests.Probe) (x : ProbeValue tests B P a) (e : Assignment (ProbeValue tests B P) Γ) :
    tuple tests B P (.cons x e) ≫ tail = tuple tests B P e
  /-- The two coordinate projections determine every arrow to the extended context. -/
  ext {Z : r.Ambient} {f g : Z ⟶ (r.input (a :: Γ)).obj (r.carrier B)} :
    f ≫ head = g ≫ head → f ≫ tail = g ≫ tail → f = g
  /-- Extend only on the actual domain of the initializer. -/
  extend : (m : r.Ambient) ⟶ (r.input (a :: Γ)).obj (r.carrier B)
  /-- The new coordinate on this entire domain is the initializer's actual arrow. -/
  extend_head : extend ≫ head = v
  /-- The old coordinates on this entire domain are its displayed inclusion. -/
  extend_tail : extend ≫ tail = m.arrow

/-- On a lifted tuple the licensed extension is the literal binder assignment. -/
theorem BinderWiring.extend_tuple {m v} (w : BinderWiring tests B (Γ := Γ) (a := a) m v)
    (P : tests.Probe) (e : Assignment (ProbeValue tests B P) Γ)
    (k : tests.probe.obj P ⟶ (m : r.Ambient)) (hk : k ≫ m.arrow = tuple tests B P e) :
    k ≫ w.extend = tuple tests B P (.cons (k ≫ v) e) := by
  apply w.ext
  · rw [Category.assoc, w.extend_head, w.head_tuple]
  · rw [Category.assoc, w.extend_tail, w.tail_tuple, hk]

/-- Two partial stages compose by a pullback on the first stage's actual
domain. At arbitrary generalized inputs both successive lifts are required. -/
theorem stageGraph_bind_iff {D : Type*} [Category* D] {X Y V Z : D}
    (m : MonoOver X) (next : (m : D) ⟶ Y) (m' : MonoOver Y) (v' : (m' : D) ⟶ V)
    (n : MonoOver X) (first : (n : D) ⟶ (m : D)) (second : (n : D) ⟶ (m' : D))
    (hn : first ≫ m.arrow = n.arrow) (pb : IsPullback first second next m'.arrow)
    (x : Z ⟶ X) (y : Z ⟶ V) :
    StageGraph n (second ≫ v') x y ↔
      ∃ k : Z ⟶ (m : D), k ≫ m.arrow = x ∧ StageGraph m' v' (k ≫ next) y := by
  constructor
  · rintro ⟨j, hj, hv⟩
    refine ⟨j ≫ first, by rw [Category.assoc, hn, hj], j ≫ second, ?_, ?_⟩
    · rw [Category.assoc, ← pb.w, Category.assoc]
    · simpa only [Category.assoc] using hv
  · rintro ⟨k, hk, j, hj, hv⟩
    obtain ⟨l, hl, hl'⟩ := pb.exists_lift k j hj.symm
    exact ⟨l, by rw [← hn, ← Category.assoc, hl, hk], by rw [← Category.assoc, hl', hv]⟩

/-- Genuine formation of individual ambient partial value arrows in
Construction 7.5. Ordinary substitution and strict binding compute their
values from the two actual domain legs. Their universal properties apply
to arbitrary ambient stages. -/
inductive GenuineGuarded (tests : StructureInputPoints.{u,v,w,o,hp,dp,h,d} r) (B : O) :
    {Γ : List S.SortType} → {s : S.SortType} → Term S Γ s →
      (m : MonoOver ((r.input Γ).obj (r.carrier B))) →
      ((m : r.Ambient) ⟶ r.view.obj (r.carrier B s)) → Prop
  | primitive (p : S.Partial) : GenuineGuarded tests B (Term.primitive (.partialOp p)) (r.domain B p) (r.partialValue B p)
  | detected {Γ s} (t : Term S Γ s) {m f} (detect : GuardDetects tests B m)
      (graph : RepresentsGuarded tests B t m f) : GenuineGuarded tests B t m f
  | substitute {Γ Δ s} (t : Term S Δ s) {m v} (body : GenuineGuarded tests B t m v)
      (θ : Substitution S Δ Γ) {f} (inputs : RepresentsTuple tests B θ f)
      (n : MonoOver ((r.input Γ).obj (r.carrier B))) (k : (n : r.Ambient) ⟶ (m : r.Ambient))
      (pb : IsPullback n.arrow k f m.arrow) : GenuineGuarded tests B (t.substitute θ) n (k ≫ v)
  | letBind {Γ a s} (init : Term S Γ a) (body : Term S (a :: Γ) s) {m v m' v'}
      (hi : GenuineGuarded tests B init m v) (hb : GenuineGuarded tests B body m' v')
      (w : BinderWiring tests B m v) (n : MonoOver ((r.input Γ).obj (r.carrier B)))
      (first : (n : r.Ambient) ⟶ (m : r.Ambient)) (second : (n : r.Ambient) ⟶ (m' : r.Ambient))
      (hn : first ≫ m.arrow = n.arrow) (pb : IsPullback first second w.extend m'.arrow) :
      GenuineGuarded tests B (init.letBind body) n (second ≫ v')

/-- Ambient formation implies the exact independently computed probe graph,
including definedness reflection of the partial term in each formation rule. -/
theorem GenuineGuarded.representsGuarded {t : Term S Γ s} {m v} (formed : GenuineGuarded tests B t m v) :
    RepresentsGuarded tests B t m v := by
  induction formed with
  | primitive p => exact representsGuarded_partial tests B p
  | detected t detect graph => exact graph
  | substitute t _ θ inputs n k pb ih =>
    intro P e y
    obtain ⟨xs, hx, hf⟩ := inputs P e
    apply (evaluates_substitute tests B P t θ e xs y hx).trans
    apply (ih P xs y).trans
    change StageGraph _ _ (tuple tests B P xs) y ↔ StageGraph n _ (tuple tests B P e) y
    rw [stageGraph_pullback_iff _ _ _ n k pb, hf]
  | letBind init body _ _ w n first second hn pb hi hb =>
    intro P e y
    rw [evaluates_let_iff]
    change (∃ x, evaluates tests B P init e x ∧ evaluates tests B P body (.cons x e) y) ↔ StageGraph n _ _ y
    rw [stageGraph_bind_iff _ w.extend _ _ n first second hn pb]
    constructor
    · rintro ⟨x, hx, hy⟩
      obtain ⟨k, hk, hv⟩ := (hi P e x).1 hx
      refine ⟨k, hk, ?_⟩
      rw [w.extend_tuple tests B P e k hk, hv]
      exact (hb P _ y).1 hy
    · rintro ⟨k, hk, hy⟩
      refine ⟨_, (hi P e _).2 ⟨k, hk, rfl⟩, (hb P _ y).2 ?_⟩
      rw [w.extend_tuple tests B P e k hk] at hy
      exact hy

end SHIGURE.SemanticChanges.ProgramTerm
