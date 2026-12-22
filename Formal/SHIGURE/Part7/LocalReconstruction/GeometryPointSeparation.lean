import Formal.SHIGURE.Part7.LocalReconstruction.GeometryPointGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryAuxiliary

/-! # Point queries separate the principal comparison (Example 22.2b)

## Implementation notes

Prove separation directly on the tagged carriers. First recover the maps on
indices. Only then do equality of the fibers and extensionality of the directed
maps apply. In particular the inverse graphs do not create a second choice.
The auxiliary value bijections do have choices on unused values. The last
equivalence therefore refers to quotient classes.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

variable {L : Type u} {m : Mode} {glue : Bool}

namespace Components

variable {X Y : Record.{u,v} m glue L}

/-- Both pieces of the structure map are determined even when two objects collapse. -/
private theorem base_eq {a b : Components X Y} (h : ∀ x, a.move x = b.move x) :
    a.base = b.base := by
  have hs : ∀ x, a.base.source x = b.base.source x := fun x =>
    Point.source.inj (h (.source x))
  have ha : ∀ x, a.base.atom x = b.base.atom x := fun x =>
    Point.atom.inj (h (.atom x))
  have ho : ∀ x, a.base.objects.obj x = b.base.objects.obj x := fun x =>
    Point.object.inj (h (.object x))
  have hm : ∀ i j (x : X.names.Op i j), HEq (a.base.objects.map x) (b.base.objects.map x) :=
    fun i j x => (Point.operation.inj (h (.operation i j x))).2.2
  generalize a.base = f, b.base = g at hs ha ho hm ⊢
  rcases f with ⟨s, t, p, q⟩
  rcases g with ⟨s', t', p', q'⟩
  have e : p = p' := funext ho
  subst p'
  have eq : @q = @q' := by
    funext i j x
    exact eq_of_heq (hm i j x)
  cases eq
  exact congrArg₂ (fun u v => BaseMap.mk u v ⟨p, @q⟩) (funext hs) (Equiv.ext ha)

/-- The law index and the signature axis determine the types of the remaining slots. -/
private theorem law_eq {a b : Components X Y} (h : ∀ x, a.move x = b.move x) :
    a.law = b.law := by
  have hi : a.law.index = b.law.index := funext fun i => Point.law.inj (h (.law i))
  have ha : a.law.axis = b.law.axis := funext fun i => Point.signature.inj (h (.signature i))
  have hq : a.law.quantity = b.law.quantity :=
    funext fun i => Point.quantity.inj (h (.quantity i))
  have hp : a.law.predicate = b.law.predicate :=
    funext fun i => Point.predicate.inj (h (.predicate i))
  have h0 : ∀ i x, HEq (a.law.input i x) (b.law.input i x) :=
    fun i x => (Point.input.inj (h (.input i x))).2
  have h1 : ∀ i x, HEq (a.law.term i x) (b.law.term i x) :=
    fun i x => (Point.term.inj (h (.term i x))).2
  have h2 : ∀ i x, HEq (a.law.result i x) (b.law.result i x) :=
    fun i x => (Point.result.inj (h (.result i x))).2
  have h3 : ∀ i x, HEq (a.law.detector i x) (b.law.detector i x) :=
    fun i x => (Point.detector.inj (h (.detector i x))).2
  have h4 : ∀ i x, HEq (a.law.coordinate i x) (b.law.coordinate i x) :=
    fun i x => (Point.coordinate.inj (h (.coordinate i x))).2
  generalize a.law = f, b.law = g at hi ha hq hp h0 h1 h2 h3 h4 ⊢
  rcases f with ⟨i, u, v, w, d, q, p, j, c⟩
  rcases g with ⟨i', u', v', w', d', q', p', j', c'⟩
  change i = i' at hi
  change j = j' at ha
  change q = q' at hq
  change p = p' at hp
  subst i' j' q' p'
  have e0 : u = u' := funext fun k => funext fun x => eq_of_heq (h0 k x)
  have e1 : v = v' := funext fun k => funext fun x => eq_of_heq (h1 k x)
  have e2 : w = w' := funext fun k => funext fun x => eq_of_heq (h2 k x)
  have e3 : d = d' := funext fun k => funext fun x => eq_of_heq (h3 k x)
  have e4 : c = c' := funext fun k => funext fun x => eq_of_heq (h4 k x)
  subst u' v' w' d' c'
  rfl

/-- For each context arrow the query includes both endpoints. The same context
index selects the correct observable ring. -/
private theorem context_eq {a b : Components X Y} (h : ∀ x, a.move x = b.move x) :
    a.context = b.context := by
  have ho : ∀ i, a.context.arrows.obj i = b.context.arrows.obj i := fun i =>
    Point.context.inj (h (.context i))
  have hm : ∀ i j (x : X.names.Arrow i j),
      HEq (a.context.arrows.map x) (b.context.arrows.map x) :=
    fun i j x => (Point.arrow.inj (h (.arrow i j x))).2.2
  have hr : ∀ i x, HEq (a.context.observable i x) (b.context.observable i x) :=
    fun i x => (Point.observable.inj (h (.observable i x))).2
  generalize a.context = f, b.context = g at ho hm hr ⊢
  rcases f with ⟨⟨p, q⟩, r⟩
  rcases g with ⟨⟨p', q'⟩, r'⟩
  have e : p = p' := funext ho
  subst p'
  have eq : @q = @q' := by
    funext i j x
    exact eq_of_heq (hm i j x)
  cases eq
  have er : r = r' := by
    funext i
    letI := X.data.context.ring i
    letI := Y.data.context.ring (p i)
    exact RingEquiv.ext fun x => eq_of_heq (hr i x)
  cases er
  rfl

/-- A dependent local datum remembers its new variable. After recovering that
variable, equality of the images is an ordinary equality in a single type. -/
private theorem link_eq {A B : Names L} {f g : m.Link A B}
    (hc : ∀ i, (m.rename f).variableMap i = (m.rename g).variableMap i)
    (hd : ∀ i x, HEq ((m.rename f).data i x) ((m.rename g).data i x))
    (hr : ∀ i, (m.rename f).relation i = (m.rename g).relation i) : f = g := by
  cases m with
  | fixed => exact Mode.fixed_unique _ _
  | explicit =>
    change Renaming A B at f g
    rcases f with ⟨p, a, r⟩
    rcases g with ⟨p', a', r'⟩
    have hp : p = p' := Equiv.ext hc
    have hq : r = r' := Equiv.ext hr
    subst p' r'
    have h : a = a' := funext fun i => Equiv.ext fun x => eq_of_heq (hd i x)
    subst a'
    rfl

/-- A raw component is determined by the coefficient homomorphism and the
three families of names, also in the equality-fixed convention. -/
private theorem raw_eq (f : OnArrows X.names.Arrow Y.names.Arrow)
    [CommRing X.names.Coeff] [CommRing Y.names.Coeff]
    (a b : RawMap m f X.names.chart Y.names.chart X.names.Coeff Y.names.Coeff)
    (he : ∀ x, a.coefficient x = b.coefficient x)
    (hc : ∀ i x, (a.atChart i).variableMap x = (b.atChart i).variableMap x)
    (hd : ∀ i x y, HEq ((a.atChart i).data x y) ((b.atChart i).data x y))
    (hr : ∀ i x, (a.atChart i).relation x = (b.atChart i).relation x) : a = b := by
  have hl : a.link = b.link := funext fun i => link_eq (hc i) (hd i) (hr i)
  exact congrArg₂ RawMap.mk (RingHom.ext he) hl

/-- Both a directed function and a bijection are determined by forward values. -/
private theorem component_eq {A B : Type u} {f g : m.Component A B}
    (h : ∀ x, m.apply f x = m.apply g x) : f = g := by
  cases m with
  | fixed => exact funext h
  | explicit => exact Equiv.ext h

/-- Separation using all the point slots of the six layers. The raw transports
are determined even when the structure or the coefficient map has a kernel. -/
theorem move_injective : Function.Injective (move (X := X) (Y := Y)) := by
  intro a b e
  have h := congrFun e
  have h₁ := base_eq h
  have h₂ := law_eq h
  have h₃ := context_eq h
  rcases a with ⟨f, q, c, s, u⟩
  rcases b with ⟨f', q', c', s', v⟩
  change f = f' at h₁
  change q = q' at h₂
  change c = c' at h₃
  subst f' q' c'
  letI := X.data.ring
  letI := Y.data.ring
  have hs : s = s' := raw_eq (X := X) (Y := Y) c.arrows s s'
    (fun x => Point.coefficient.inj (h (.coefficient x)))
    (fun i x => eq_of_heq (Point.variableName.inj (h (.variableName i x))).2)
    (fun i x y => (Point.datum.inj (h (.datum i x y))).2.2)
    (fun i x => eq_of_heq (Point.relation.inj (h (.relation i x))).2)
  subst s'
  obtain ⟨p, r, w⟩ := u
  obtain ⟨p', r', w'⟩ := v
  have hp : p = p' := funext fun i => component_eq fun x =>
    eq_of_heq (Point.support.inj (h (.support i x))).2
  have hr : r = r' := funext fun i => component_eq fun x =>
    eq_of_heq (Point.axis.inj (h (.axis i x))).2
  have hw : w = w' := funext fun i => component_eq fun x =>
    eq_of_heq (Point.realized.inj (h (.realized i x))).2
  subst p' r' w'
  rfl

end Components

namespace LocalRecord

variable {X Y : LocalRecord.{u,v} m glue L}

/-- The joint queries determine both the forward and the required inverse
entries of the independent comparison tables. -/
theorem point_ext {f g : X ⟶ Y}
    (h : ∀ x y, (pointGraph f).graph () x y ↔ (pointGraph g).graph () x y) : f = g := by
  apply (fullyFaithful m glue L).map_injective
  apply Subtype.ext
  apply Components.move_injective
  funext x
  exact (point_slot f x _).mp ((h x _).mpr ((point_slot g x _).mpr rfl))

/-- Two presentation classes agree exactly when all their principal point answers
agree. No value of a chosen auxiliary identification appears among the queries. -/
theorem classes_eq_iff (f g : (Auxiliary.tables m glue L).Arrows X Y) :
    f = g ↔ ∀ x y, (pointGraph ((Auxiliary.tables m glue L).erase X Y f)).graph () x y ↔
      (pointGraph ((Auxiliary.tables m glue L).erase X Y g)).graph () x y := by
  constructor
  · rintro rfl x y
    exact Iff.rfl
  · exact fun h => ((Auxiliary.tables m glue L).erase X Y).injective (point_ext h)

end LocalRecord

end SHIGURE.Reconstruction.Geometry
