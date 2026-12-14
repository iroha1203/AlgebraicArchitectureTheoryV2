import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.GroupExtension.Defs

/-! # Root coordinates for changes of a reversible protocol (Chapter 9.4–9.5)

## Implementation notes

Named edges act by equivalences. The free-groupoid functor composes these equivalences
along signed paths, and the quotient functor descends their action through the path laws.
A change stores its visible component alongside the permutation of the total state space.
This representation retains the visible action on vertices with empty fibers. A root
system labels components and records paths to their vertices; these choices enter only
the coordinate maps. The right kernel action is defined directly on projection fibers.
-/
namespace SHIGURE.Holonomy

open CategoryTheory
universe u v w t

variable {V : Type u} [Quiver.{v} V]

/-- In Definition 9.10, a signed word of named edges gives a morphism of this free groupoid before
imposing the path laws. -/
abbrev Free (V : Type u) [Quiver.{v} V] := Quiver.FreeGroupoid V

/-- The generating data of Definition 9.10 assign a set of states to each vertex and a bijection to
each named edge. The inverse bijection supplies traversal in the opposite direction. -/
structure EdgeSystem (V : Type u) [Quiver.{v} V] where
  fiber : V → Type w
  edge : ∀ {v w : V}, (v ⟶ w) → (fiber v ≃ fiber w)

/-- Regard the edge bijections of Definition 9.10 as arrows in the core of the category of types.
This is the generator assignment extended by the free groupoid. -/
def EdgeSystem.prefunctor (X : EdgeSystem V) : V ⥤q Core (Type _) where
  obj v := ⟨X.fiber v⟩
  map e := ⟨(X.edge e).toIso⟩

/-- Extend the edge bijections of Definition 9.10 to signed words by the universal property of the
free groupoid. -/
def EdgeSystem.freeAction (X : EdgeSystem V) := Quiver.FreeGroupoid.lift X.prefunctor

/-- A choice of generating equations between parallel signed paths in Definition 9.10. The quotient
category closes these equations under composition. -/
abbrev Law (V : Type u) [Quiver.{v} V] := HomRel (Free V)

/-- A reversible protocol from Definition 9.10. Its edge action satisfies each generating path
equation, so it descends to the presented groupoid. -/
structure Model (R : Law V) extends EdgeSystem V where
  respects : ∀ (x y : Free V) (p q : x ⟶ y), R p q →
    toEdgeSystem.freeAction.map p = toEdgeSystem.freeAction.map q

variable {R : Law V}

/-- The groupoid presented by the named edges and path equations of Definition 9.10. Its morphisms
act on the fibers of any model satisfying those equations. -/
abbrev Paths (R : Law V) := CategoryTheory.Quotient R

/-- Send a vertex of the named graph to its object in the quotient path groupoid of Definition 9.10.
-/
def vertex (R : Law V) (x : V) : Paths R :=
  (CategoryTheory.Quotient.functor R).obj ((Quiver.FreeGroupoid.of V).obj x)

/-- A morphism between the indicated vertices in the presented groupoid of Definition 9.10. Changing
the signed-word representative preserves transport. -/
abbrev Path (R : Law V) (x y : V) := vertex R x ⟶ vertex R y

/-- The image of a forward edge in the presented groupoid of Definition 9.10. This map connects the
primitive edge operation to transport. -/
def namedEdge (R : Law V) {x y : V} (e : x ⟶ y) : Path R x y :=
  (CategoryTheory.Quotient.functor R).map ((Quiver.FreeGroupoid.of V).map e)

/-- Descend the free action through the equations of Definition 9.10 using the model’s proof that
equal paths induce equal bijections. -/
def Model.pathAction (X : Model R) :=
  CategoryTheory.Quotient.lift R X.toEdgeSystem.freeAction X.respects

/-- Forget the inverse maps of the descended bijections to obtain the set-valued functor of
Definition 9.10. Naturality of an additional observation can be expressed using its underlying
functions. -/
def Model.toSets (X : Model R) := X.pathAction ⋙ Core.inclusion _

/-- The bijection between endpoint fibers induced by a presented path in Definition 9.10. For a
chosen root path it supplies the transport used in (9.8)–(9.10). -/
def Model.transport (X : Model R) {x y : V} (p : Path R x y) : X.fiber x ≃ X.fiber y :=
  (X.pathAction.map p).iso.toEquiv

/-- For a forward generator in Definition 9.10, transport recovers the given edge bijection. This
identifies the path form of naturality with (9.7) on generators. -/
theorem Model.transport_namedEdge (X : Model R) {x y : V} (e : x ⟶ y) :
    X.transport (namedEdge R e) = X.edge e := by
  change ((CategoryTheory.Paths.lift (Quiver.Symmetrify.lift X.toEdgeSystem.prefunctor)).map
    e.toPosPath).iso.toEquiv = _
  rw [CategoryTheory.Paths.lift_toPath]
  rfl

/-- Transport along the empty path in the presented groupoid. -/
private theorem transport_id (X : Model R) (v : V) :
    X.transport (𝟙 (vertex R v)) = Equiv.refl _ := by
  unfold Model.transport
  rw [X.pathAction.map_id]
  rfl

/-- Concatenating paths applies their transports in traversal order. -/
private theorem transport_comp (X : Model R) {u v w : V} (p : Path R u v) (q : Path R v w) :
    X.transport (p ≫ q) = (X.transport p).trans (X.transport q) := by
  unfold Model.transport
  rw [Functor.map_comp]
  rfl

/-- Definition 9.10 assigns bijections to paths, so the inverse path supplies the inverse needed for
closure of holonomy. -/
private theorem transport_inv (X : Model R) {u v : V} (p : Path R u v) :
    X.transport (Groupoid.inv p) = (X.transport p).symm := by
  ext z
  apply (X.transport p).injective
  change ((X.transport (Groupoid.inv p)).trans (X.transport p)) z = _
  rw [← transport_comp, Groupoid.inv_comp, transport_id, Equiv.apply_symm_apply]
  rfl

/-- The specified visible group of Definition 9.10 acts faithfully on vertices and named edges
together. Its action takes each generating equation to an equality in the path quotient. -/
structure Visible (R : Law V) (G : Type t) [Group G] where
  vertexMap : G →* Equiv.Perm V
  edgeMap : ∀ (g : G) {x y : V}, (x ⟶ y) → (vertexMap g x ⟶ vertexMap g y)
  edge_one : ∀ {x y : V} (e : x ⟶ y), HEq (edgeMap 1 e) e
  edge_mul : ∀ g h {x y : V} (e : x ⟶ y), HEq (edgeMap (g * h) e) (edgeMap g (edgeMap h e))
  faithful : ∀ g, vertexMap g = 1 → (∀ {x y : V} (e : x ⟶ y), HEq (edgeMap g e) e) → g = 1
  preserves : ∀ (g : G) {x y : Free V} (p q : x ⟶ y), R p q →
    let F := Quiver.freeGroupoidFunctor
      ({ obj := vertexMap g, map := edgeMap g } : V ⥤q V)
    (CategoryTheory.Quotient.functor R).map (F.map p) =
      (CategoryTheory.Quotient.functor R).map (F.map q)

variable {G : Type t} [Group G]

/-- Extend a visible change from vertices and edges to the presented groupoid of Definition 9.10.
The preservation of generating equations makes the extension well defined. -/
def Visible.onPaths (A : Visible R G) (g : G) : Paths R ⥤ Paths R :=
  let F := Quiver.freeGroupoidFunctor
    ({ obj := A.vertexMap g, map := A.edgeMap g } : V ⥤q V)
  CategoryTheory.Quotient.lift R (F ⋙ CategoryTheory.Quotient.functor R)
    (fun _ _ p q h => A.preserves g p q h)

/-- Apply a visible change to a path with specified endpoints. Transport along this image gives the
transformed path action in (9.9) and (9.10). -/
def Visible.mapPath (A : Visible R G) (g : G) {x y : V} (p : Path R x y) :
    Path R (A.vertexMap g x) (A.vertexMap g y) := (A.onPaths g).map p

/-- The visible functor sends an edge generator to its prescribed image. -/
private theorem map_named (A : Visible R G) (g : G) {u v : V} (e : u ⟶ v) :
    A.mapPath g (namedEdge R e) = namedEdge R (A.edgeMap g e) := by
  let F : V ⥤q Free V := ({obj := A.vertexMap g, map := A.edgeMap g} : V ⥤q V).comp
    (Quiver.FreeGroupoid.of V)
  change (CategoryTheory.Quotient.functor R).map
    ((CategoryTheory.Paths.lift (Quiver.Symmetrify.lift F)).map e.toPosPath) = _
  rw [CategoryTheory.Paths.lift_toPath]
  rfl

/-- The visible functor acts on backward traversals by the groupoid inverse. -/
private theorem map_invPath (A : Visible R G) (g : G) {u v : V} (p : Path R u v) :
    A.mapPath g (Groupoid.inv p) = Groupoid.inv (A.mapPath g p) := by
  simpa only [Visible.mapPath, Groupoid.inv_eq_inv] using (A.onPaths g).map_inv p

/-- Signed words generate paths after both the free reduction and the prescribed path laws. -/
private theorem path_induction
    (P : ∀ {u v : V}, Path R u v → Prop)
    (hid : ∀ u, P (𝟙 (vertex R u)))
    (hedge : ∀ {u v : V} (e : u ⟶ v), P (namedEdge R e))
    (hinv : ∀ {u v : V} (p : Path R u v), P p → P (Groupoid.inv p))
    (hcomp : ∀ {u v w : V} (p : Path R u v) (q : Path R v w), P p → P q → P (p ≫ q))
    {u v : V} (p : Path R u v) : P p := by
  let F := (CategoryTheory.Quotient.functor (@Quiver.FreeGroupoid.redStep V _)) ⋙
    (CategoryTheory.Quotient.functor R)
  obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor R).map_surjective p
  obtain ⟨w, rfl⟩ := (CategoryTheory.Quotient.functor (@Quiver.FreeGroupoid.redStep V _)).map_surjective f
  change P (F.map w)
  induction w with
  | nil => exact hid _
  | cons w e ih =>
    change P (F.map (w ≫ Quiver.Hom.toPath e))
    rw [F.map_comp]
    apply hcomp _ _ ih
    cases e with
    | inl e => exact hedge e
    | inr e =>
      have h := hinv _ (hedge e)
      change P (Quot.mk _ (Quot.mk _ (Quiver.Path.reverse e.toPosPath))) at h
      rw [Quiver.Path.reverse_toPath] at h
      exact h

variable (X : Model R) (A : Visible R G)

/-- Equation (9.7) of Definition 9.10. A lift supplies a bijection from each vertex fiber to its
visible image, intertwining the two actions on each named edge. -/
structure Lift (g : G) where
  atVertex : ∀ v, X.fiber v ≃ X.fiber (A.vertexMap g v)
  natural : ∀ {v w : V} (e : v ⟶ w),
    (X.edge e).trans (atVertex w) = (atVertex v).trans (X.edge (A.edgeMap g e))

/-- The disjoint union of vertex fibers in Definition 9.10. A state carries its vertex even when
distinct fibers have the same underlying set. -/
abbrev State := Sigma X.fiber

/-- The vertex projection on total states in Definition 9.10. A lift covering a visible change sends
this observation to the prescribed image vertex. -/
def observe (s : State X) : V := s.1

/-- The graph of the named partial operation in Definition 9.10. Its source state must lie over the
source vertex and its target is obtained by the edge bijection. -/
def Step {v w : V} (e : v ⟶ w) (s t : State X) : Prop :=
  ∃ z : X.fiber v, s = ⟨v, z⟩ ∧ t = ⟨w, X.edge e z⟩

/-- The total-state form of (9.7) requires the prescribed action on the vertex observation and
preservation and reflection of every named step. -/
def Preserves (g : G) (f : Equiv.Perm (State X)) : Prop :=
  (∀ s, observe X (f s) = A.vertexMap g (observe X s)) ∧
  ∀ {v w : V} (e : v ⟶ w) (s t : State X),
    Step X e s t ↔ Step X (A.edgeMap g e) (f s) (f t)

/-- A labelled step can be compared after identifying both endpoints and the edge. -/
private theorem step_congr {u v u' v' : V} {e : u ⟶ v} {e' : u' ⟶ v'}
    (hu : u = u') (hv : v = v') (he : HEq e e') (s t : State X) :
    Step X e s t ↔ Step X e' s t := by
  subst u' v'
  cases eq_of_heq he
  rfl

/-- The visible identity preserves the labelled graph of an edge. -/
private theorem step_one {u v : V} (e : u ⟶ v) (s t : State X) :
    Step X (A.edgeMap 1 e) s t ↔ Step X e s t :=
  step_congr X (by simp) (by simp) (A.edge_one e) s t

/-- The graph of an edge transformed by a product agrees with its successive transforms. -/
private theorem step_mul (g h : G) {u v : V} (e : u ⟶ v) (s t : State X) :
    Step X (A.edgeMap (g * h) e) s t ↔ Step X (A.edgeMap g (A.edgeMap h e)) s t :=
  step_congr X (by simp) (by simp) (A.edge_mul g h e) s t

/-- The subgroup of Proposition 9.14 consists of pairs of a visible change and a compatible
total-state permutation. Componentwise composition realizes (9.12). -/
def changeSubgroup : Subgroup (G × Equiv.Perm (State X)) where
  carrier := {p | Preserves X A p.1 p.2}
  one_mem' := by
    change Preserves X A 1 1
    exact ⟨fun s => by simp, fun e s t => (step_one X A e s t).symm⟩
  mul_mem' := by
    rintro ⟨g, f⟩ ⟨h, k⟩ (hf : Preserves X A g f) (hk : Preserves X A h k)
    constructor
    · intro s
      change observe X (f (k s)) = A.vertexMap (g * h) _
      rw [hf.1, hk.1, map_mul]
      rfl
    · intro u v e s t
      exact ((hk.2 e s t).trans (hf.2 _ _ _)).trans (step_mul X A g h e _ _).symm
  inv_mem' := by
    rintro ⟨g, f⟩ (hf : Preserves X A g f)
    constructor
    · intro s
      change observe X (f.symm s) = A.vertexMap g⁻¹ (observe X s)
      apply (A.vertexMap g).injective
      simpa using (hf.1 (f.symm s)).symm
    · intro u v e s t
      change Step X e s t ↔ Step X (A.edgeMap g⁻¹ e) (f.symm s) (f.symm t)
      have hprod := congrArg (fun h => Step X (A.edgeMap h e) s t) (mul_inv_cancel g)
      exact (((step_one X A e s t).symm.trans hprod.symm.to_iff).trans
        (step_mul X A g g⁻¹ e s t)).trans (by
        simpa only [Equiv.apply_symm_apply] using (hf.2 (A.edgeMap g⁻¹ e) (f.symm s) (f.symm t)).symm)

/-- The group of actual changes in Proposition 9.14. Recording the visible element alongside the
state permutation retains its action on vertices with empty fibers. -/
abbrev Change := ↥(changeSubgroup X A)

/-- The homomorphism of Proposition 9.14 sending an actual change to its visible element. Its fibers
classify the lifts with a prescribed visible action. -/
def projection : Change X A →* G :=
  (MonoidHom.fst _ _).comp (changeSubgroup X A).subtype

/-- The kernel in Proposition 9.14 consists of the changes covering the visible identity. It acts on
every nonempty projection fiber by right multiplication. -/
abbrev Vertical := (projection X A).ker
/-- The image subgroup in Proposition 9.14 consists precisely of visible elements admitting a
compatible change of the total state. -/
abbrev Liftable := (projection X A).range

/-- The exact extension of Proposition 9.14. Restricting the projection to its image gives a
surjection with the vertical changes as its kernel. -/
def changeExtension : GroupExtension (Vertical X A) (Change X A) (Liftable X A) where
  inl := (projection X A).ker.subtype
  rightHom := (projection X A).rangeRestrict
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := by rw [Subgroup.range_subtype, MonoidHom.ker_rangeRestrict]
  rightHom_surjective := (projection X A).rangeRestrict_surjective

/-- The vertex functions determine a lift, including all its naturality proofs. -/
private theorem lift_ext {g : G} {a b : Lift X A g}
    (h : ∀ v z, a.atVertex v z = b.atVertex v z) : a = b := by
  cases a
  cases b
  congr
  exact funext fun v => Equiv.ext (h v)

/-- Recover a fiber element from a total state with a specified vertex observation. -/
private theorem sigma_over {v : V} {s : State X} (h : observe X s = v) :
    ∃ z : X.fiber v, s = ⟨v, z⟩ := by
  rcases s with ⟨u, z⟩
  change u = v at h
  subst v
  exact ⟨z, rfl⟩

/-- Equation (9.7) gives preservation and reflection of each named step on the total state. -/
private theorem total_preserves {g : G} (a : Lift X A g) :
    Preserves X A g (Equiv.sigmaCongr (A.vertexMap g) a.atVertex) := by
  let f := Equiv.sigmaCongr (A.vertexMap g) a.atVertex
  constructor
  · rintro ⟨v, z⟩
    rfl
  · intro v w e s t
    have square (z : X.fiber v) := Equiv.congr_fun (a.natural e) z
    change Step X e s t ↔ Step X (A.edgeMap g e) (f s) (f t)
    constructor
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨_, rfl, congrArg (Sigma.mk _) (square z)⟩
    · rintro ⟨z', hs, ht⟩
      obtain ⟨z, rfl⟩ := (a.atVertex v).surjective z'
      refine ⟨z, f.injective hs, f.injective ?_⟩
      exact ht.trans (congrArg (Sigma.mk _) (square z).symm)

/-- Restriction of a total permutation covering a visible bijection is bijective on fibers. -/
private theorem lift_of_total {g : G} (f : Equiv.Perm (State X)) (hf : Preserves X A g f) :
    ∃ a : Lift X A g, ∀ v z, f ⟨v, z⟩ = ⟨A.vertexMap g v, a.atVertex v z⟩ := by
  classical
  have over (v : V) (z : X.fiber v) :
      ∃ t : X.fiber (A.vertexMap g v), f ⟨v, z⟩ = ⟨A.vertexMap g v, t⟩ :=
    sigma_over X (hf.1 ⟨v, z⟩)
  choose b hb using over
  have bij (v : V) : Function.Bijective (b v) := by
    constructor
    · intro z t eq
      exact sigma_mk_injective (f.injective ((hb v z).trans ((congrArg (Sigma.mk _) eq).trans (hb v t).symm)))
    · intro t
      obtain ⟨⟨u, z⟩, eq⟩ := f.surjective ⟨A.vertexMap g v, t⟩
      have huv := (A.vertexMap g).injective (congrArg Sigma.fst ((hb u z).symm.trans eq))
      subst u
      exact ⟨z, sigma_mk_injective ((hb v z).symm.trans eq)⟩
  refine ⟨⟨fun v => Equiv.ofBijective (b v) (bij v), ?_⟩, hb⟩
  intro v w e
  ext z
  obtain ⟨t, ht, ht'⟩ := (hf.2 e _ _).mp ⟨z, rfl, rfl⟩
  have hz := sigma_mk_injective ((hb v z).symm.trans ht)
  exact (sigma_mk_injective ((hb w (X.edge e z)).symm.trans ht')).trans
    (congrArg (X.edge (A.edgeMap g e)) hz.symm)

/-- Definition 9.10 in total-state form. An edge-intertwining fiber family defines a permutation
covering the prescribed visible action, with the displayed formula specifying its value on every
state. -/
theorem lift_total_equivalence (g : G) :
    ∃ E : Lift X A g ≃ {f : Equiv.Perm (State X) // Preserves X A g f},
      ∀ a v z, (E a).val ⟨v, z⟩ = ⟨A.vertexMap g v, a.atVertex v z⟩ := by
  classical
  let F (a : Lift X A g) : {f : Equiv.Perm (State X) // Preserves X A g f} :=
    ⟨Equiv.sigmaCongr (A.vertexMap g) a.atVertex, total_preserves X A a⟩
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, fun _ _ _ => rfl⟩
  · intro a b h
    apply lift_ext X A
    intro v z
    exact sigma_mk_injective (congrArg (fun k => (k : {f // Preserves X A g f}).val ⟨v, z⟩) h)
  · rintro ⟨f, hf⟩
    obtain ⟨a, ha⟩ := lift_of_total X A f hf
    refine ⟨a, Subtype.ext (Equiv.ext ?_)⟩
    rintro ⟨v, z⟩
    exact (ha v z).symm

/-- The projection fiber of Proposition 9.14 over a specified visible element. Its elements retain
their actual state permutations. -/
abbrev ChangeFiber (g : G) := {a : Change X A // projection X A a = g}

/-- The projection fiber in Proposition 9.14 represents all lifts satisfying (9.7) for the fixed
visible element. The equivalence evaluates on states by applying the corresponding vertex bijection.
-/
theorem lift_fiber_equivalence (g : G) :
    ∃ E : Lift X A g ≃ ChangeFiber X A g,
      ∀ a v z, (E a).val.val.2 ⟨v, z⟩ = ⟨A.vertexMap g v, a.atVertex v z⟩ := by
  obtain ⟨F, hF⟩ := lift_total_equivalence X A g
  let E : {f : Equiv.Perm (State X) // Preserves X A g f} ≃ ChangeFiber X A g :=
    { toFun := fun f => ⟨⟨⟨g, f.val⟩, f.property⟩, rfl⟩
      invFun := fun ⟨⟨⟨h, f⟩, hf⟩, eq⟩ => ⟨f, (show h = g from eq) ▸ hf⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨⟨h, f⟩, hf⟩, eq⟩; change h = g at eq; subst h; rfl }
  exact ⟨F.trans E, hF⟩

/-- The two components of the product in (9.12) are the products of the visible elements and of
their total-state permutations, in the same order. -/
theorem change_mul (a b : Change X A) :
    (a * b).val = (a.val.1 * b.val.1, a.val.2 * b.val.2) := rfl

/-- The inverse in (9.12) acts by the inverse visible element and the inverse permutation on the
total state. -/
theorem change_inv (a : Change X A) :
    (a⁻¹).val = (a.val.1⁻¹, a.val.2⁻¹) := rfl

/-- Proposition 9.14 identifies membership in the image of the change projection with existence of a
fiber family solving (9.7). -/
theorem liftable_iff (g : G) : g ∈ Liftable X A ↔ Nonempty (Lift X A g) := by
  obtain ⟨E, _⟩ := lift_fiber_equivalence X A g
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨E.symm ⟨a, ha⟩⟩
  · rintro ⟨a⟩
    exact ⟨(E a).val, (E a).property⟩

/-- The right action in Proposition 9.14 multiplies a change by a kernel element. Its visible
component stays fixed because the kernel projects to the identity. -/
def rightTranslate {g : G} (a : ChangeFiber X A g) (k : Vertical X A) :
    ChangeFiber X A g := ⟨a.val * k.val, by rw [map_mul, a.property, show projection X A k.val = 1 from k.property, mul_one]⟩

/-- The identity vertical change fixes each point of the projection fiber, giving the unit law for
the action in Proposition 9.14. -/
theorem rightTranslate_one {g : G} (a : ChangeFiber X A g) : rightTranslate X A a 1 = a := by
  apply Subtype.ext
  exact mul_one _

/-- Successive right translations amount to right multiplication by the two vertical changes in
their original order, as required for the action in Proposition 9.14. -/
theorem rightTranslate_mul {g : G} (a : ChangeFiber X A g) (k l : Vertical X A) :
    rightTranslate X A (rightTranslate X A a k) l = rightTranslate X A a (k * l) := by
  apply Subtype.ext
  exact mul_assoc _ _ _

/-- For a liftable visible element, Proposition 9.14 gives a nonempty fiber and a unique vertical
translator between any two of its points. The translator from a to b is the product of the inverse
of a with b. -/
theorem lift_torsor (g : Liftable X A) :
    Nonempty (ChangeFiber X A g.val) ∧ ∀ a b : ChangeFiber X A g.val,
      ∃! k : Vertical X A, rightTranslate X A a k = b := by
  obtain ⟨z, hz⟩ := g.property
  refine ⟨⟨⟨z, hz⟩⟩, fun a b => ?_⟩
  refine ⟨⟨a.val⁻¹ * b.val, ?_⟩, Subtype.ext (mul_inv_cancel_left _ _), ?_⟩
  · change projection X A (a.val⁻¹ * b.val) = 1
    rw [map_mul, map_inv, a.property, b.property, inv_mul_cancel]
  · intro k hk
    apply Subtype.ext
    exact (eq_inv_mul_iff_mul_eq).mpr (congrArg Subtype.val hk)

/-- The choices in Definition 9.10 assign a single root to each component and a path from it to
every vertex of that component, normalized to the identity at the root. -/
structure Roots (R : Law V) (J : Type*) where
  component : V → J
  root : J → V
  root_mem : ∀ j, component (root j) = j
  edge_mem : ∀ {v w : V}, (v ⟶ w) → component v = component w
  path : ∀ j v, component v = j → Path R (root j) v
  normalized : ∀ j, path j (root j) (root_mem j) = 𝟙 _

variable {J : Type*} (D : Roots R J)

/-- The subgroup in Definition 9.10 formed by transports of loops based at the specified vertex. The
group operation is composition on that vertex fiber. -/
def holonomy (v : V) : Subgroup (Equiv.Perm (X.fiber v)) where
  carrier := {b | ∃ p : Path R v v, X.transport p = b}
  one_mem' := ⟨𝟙 _, transport_id X v⟩
  mul_mem' := by
    rintro a b ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨q ≫ p, transport_comp X q p⟩
  inv_mem' := by
    rintro a ⟨p, rfl⟩
    exact ⟨Groupoid.inv p, transport_inv X p⟩

/-- The path underlying (9.8) goes from the chosen root to the source of an edge, traverses the
edge, then returns along the inverse of the chosen target path. -/
def rootLoop (j : J) {v w : V} (e : v ⟶ w) (hv : D.component v = j) :
    Path R (D.root j) (D.root j) :=
  D.path j v hv ≫ namedEdge R e ≫ Groupoid.inv (D.path j w ((D.edge_mem e).symm.trans hv))

/-- Constancy of the component label along generators extends to signed paths. -/
private theorem path_component {u v : V} (p : Path R u v) : D.component u = D.component v :=
  path_induction (fun {u v} _ => D.component u = D.component v) (fun _ => rfl)
    (fun e => D.edge_mem e) (fun _ h => h.symm) (fun _ _ h k => h.trans k) p

/-- Lemma 9.11. After imposing the path laws, the transports of the named-edge loops (9.8) generate
every return-path permutation. The roots and connecting paths are those of the chosen component
system. -/
theorem holonomy_generated (j : J) : holonomy X (D.root j) =
    Subgroup.closure {b | ∃ (v w : V) (e : v ⟶ w) (hv : D.component v = j),
      X.transport (rootLoop D j e hv) = b} := by
  let S : Set (Equiv.Perm (X.fiber (D.root j))) := {b | ∃ (v w : V) (e : v ⟶ w)
    (hv : D.component v = j), X.transport (rootLoop D j e hv) = b}
  let K := Subgroup.closure S
  apply le_antisymm
  · rintro b ⟨p, rfl⟩
    have mem {u v : V} (p : Path R u v) (hu : D.component u = j) (hv : D.component v = j) :
        X.transport (D.path j u hu ≫ p ≫ Groupoid.inv (D.path j v hv)) ∈ K := by
      revert hu hv
      apply path_induction (fun {u v} p => ∀ (hu : D.component u = j) (hv : D.component v = j),
        X.transport (D.path j u hu ≫ p ≫ Groupoid.inv (D.path j v hv)) ∈ K) _ _ _ _ p
      · intro u hu _
        rw [Category.id_comp, Groupoid.comp_inv, transport_id]
        exact K.one_mem
      · intro u v e hu hv
        exact Subgroup.subset_closure (show _ ∈ S from ⟨u, v, e, hu, rfl⟩)
      · intro u v p ih hv hu
        have h := K.inv_mem (ih hu hv)
        rw [← show (X.transport (D.path j u hu ≫ p ≫ Groupoid.inv (D.path j v hv))).symm =
          (X.transport (D.path j u hu ≫ p ≫ Groupoid.inv (D.path j v hv)))⁻¹ from rfl,
          ← transport_inv] at h
        simpa only [Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv, Category.assoc] using h
      · intro u v w p q hp hq hu hw
        have hv := (path_component D p).symm.trans hu
        have h := K.mul_mem (hq hv hw) (hp hu hv)
        change (X.transport (D.path j u hu ≫ p ≫ Groupoid.inv (D.path j v hv))).trans
          (X.transport (D.path j v hv ≫ q ≫ Groupoid.inv (D.path j w hw))) ∈ K at h
        rw [← transport_comp] at h
        simpa only [Category.assoc, Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc] using h
    simpa [D.normalized, Groupoid.inv_eq_inv] using mem p (D.root_mem j) (D.root_mem j)
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v, w, e, hv, rfl⟩
    exact ⟨rootLoop D j e hv, rfl⟩

/-- An edgewise commuting family of functions commutes with transport on the presented groupoid. -/
private theorem natural_on_paths (F : Paths R ⥤ Type*) (H : Paths R ⥤ Type*)
    (a : ∀ v : V, F.obj (vertex R v) → H.obj (vertex R v))
    (h : ∀ {u v : V} (e : u ⟶ v) z, a v (F.map (namedEdge R e) z) =
      H.map (namedEdge R e) (a u z))
    {u v : V} (p : Path R u v) (z : F.obj (vertex R u)) :
    a v (F.map p z) = H.map p (a u z) := by
  revert z
  apply path_induction (fun {u v} p => ∀ z, a v (F.map p z) = H.map p (a u z)) _ @h _ _ p
  · intro u z
    simp
  · intro u v p hp z
    have h₁ : F.map p (F.map (Groupoid.inv p) z) = z := by
      change (F.map (Groupoid.inv p) ≫ F.map p) z = _
      rw [← F.map_comp, Groupoid.inv_comp, F.map_id]
      rfl
    have h₂ (y : H.obj (vertex R u)) : H.map (Groupoid.inv p) (H.map p y) = y := by
      change (H.map p ≫ H.map (Groupoid.inv p)) y = _
      rw [← H.map_comp, Groupoid.comp_inv, H.map_id]
      rfl
    exact (h₂ _).symm.trans (congrArg (H.map (Groupoid.inv p)) ((hp _).symm.trans (congrArg (a v) h₁)))
  · intro u v w p q hp hq z
    rw [F.map_comp, H.map_comp]
    exact (hq _).trans (congrArg (H.map q) (hp _))

/-- Equation (9.7) extends from named edges to arbitrary signed paths. -/
private theorem lift_on_path {g : G} (a : Lift X A g) {u v : V} (p : Path R u v) (z : X.fiber u) :
    a.atVertex v (X.transport p z) = X.transport (A.mapPath g p) (a.atVertex u z) := by
  apply natural_on_paths X.toSets ((A.onPaths g) ⋙ X.toSets) (fun v => a.atVertex v) _ p z
  intro u v e z
  change a.atVertex v (X.transport (namedEdge R e) z) =
    X.transport (A.mapPath g (namedEdge R e)) (a.atVertex u z)
  rw [map_named, Model.transport_namedEdge, Model.transport_namedEdge]
  exact Equiv.congr_fun (a.natural e) z

/-- Transport along any path determines the lift at its endpoint from the value at its start. -/
private theorem reconstruct_at {g : G} (a : Lift X A g) {u v : V} (p : Path R u v) :
    ((X.transport p).symm.trans (a.atVertex u)).trans (X.transport (A.mapPath g p)) =
      a.atVertex v := by
  ext z
  simpa using (lift_on_path X A a p ((X.transport p).symm z)).symm

/-- The root bijections in Theorem 9.12 satisfy (9.9) on every named-edge loop. These equations
compare the original loop transports with their visible images. -/
structure RootData (g : G) where
  atRoot : ∀ j, X.fiber (D.root j) ≃ X.fiber (A.vertexMap g (D.root j))
  intertwines : ∀ j {v w : V} (e : v ⟶ w) (hv : D.component v = j),
    (X.transport (rootLoop D j e hv)).trans (atRoot j) =
      (atRoot j).trans (X.transport (A.mapPath g (rootLoop D j e hv)))

/-- The root-loop equation implies edge naturality for the reconstructed bijections. -/
private theorem reconstruction_square {g : G} (b : RootData X A D g) (j : J)
    {v w : V} (e : v ⟶ w) (hv : D.component v = j) (hw : D.component w = j) (z : X.fiber v) :
    X.transport (A.mapPath g (D.path j w hw))
        (b.atRoot j ((X.transport (D.path j w hw)).symm (X.edge e z))) =
      X.edge (A.edgeMap g e) (X.transport (A.mapPath g (D.path j v hv))
        (b.atRoot j ((X.transport (D.path j v hv)).symm z))) := by
  have h := Equiv.congr_fun (b.intertwines j e hv) ((X.transport (D.path j v hv)).symm z)
  have mcomp {u v w : V} (p : Path R u v) (q : Path R v w) :
      A.mapPath g (p ≫ q) = A.mapPath g p ≫ A.mapPath g q := (A.onPaths g).map_comp p q
  simp only [rootLoop, mcomp, map_invPath, map_named, transport_comp, transport_inv,
    Model.transport_namedEdge, Equiv.trans_apply, Equiv.apply_symm_apply] at h
  simpa using congrArg (X.transport (A.mapPath g (D.path j w hw))) h

/-- The root bijections determine the entire family satisfying (9.9). -/
private theorem rootData_ext {g : G} {a b : RootData X A D g} (h : ∀ j, a.atRoot j = b.atRoot j) :
    a = b := by
  cases a
  cases b
  congr
  exact funext h

/-- Evaluate a component-indexed expression at an equal label with the corresponding witness. -/
private theorem change_component {T : Sort*} {i j : J} (h : i = j)
    (F : (k : J) → i = k → T) : F i rfl = F j h := by
  subst j
  rfl

/-- Theorem 9.12. Restrict a lift to each chosen root, then recover the vertex bijections from those
root values by transport along the chosen paths as in (9.10). -/
def rootEquiv (g : G) : Lift X A g ≃ RootData X A D g where
  toFun a := {
    atRoot := fun j => a.atVertex (D.root j)
    intertwines := by
      intro j v w e hv
      exact Equiv.ext (lift_on_path X A a _) }
  invFun b := {
    atVertex := fun v => let p := D.path (D.component v) v rfl
                         ((X.transport p).symm.trans (b.atRoot _)).trans (X.transport (A.mapPath g p))
    natural := by
      intro v w e
      ext z
      let recAt (w : V) (i : J) (hw : D.component w = i) :=
        ((X.transport (D.path i w hw)).symm.trans (b.atRoot i)).trans
          (X.transport (A.mapPath g (D.path i w hw)))
      change recAt w _ rfl (X.edge e z) = X.edge (A.edgeMap g e) (recAt v _ rfl z)
      rw [change_component (D.edge_mem e).symm (recAt w)]
      exact reconstruction_square X A D b _ e rfl _ z }
  left_inv := by
    intro a
    apply lift_ext X A
    intro v z
    exact Equiv.congr_fun (reconstruct_at X A a (D.path (D.component v) v rfl)) z
  right_inv := by
    intro b
    apply rootData_ext X A D
    intro j
    change ((X.transport (D.path (D.component (D.root j)) (D.root j) rfl)).symm.trans
      (b.atRoot _)).trans (X.transport (A.mapPath g (D.path _ (D.root j) rfl))) = _
    rw [change_component (D.root_mem j) (fun i hi =>
      ((X.transport (D.path i (D.root j) hi)).symm.trans (b.atRoot i)).trans
        (X.transport (A.mapPath g (D.path i (D.root j) hi))))]
    rw [D.normalized, show A.mapPath g (𝟙 (vertex R (D.root j))) = 𝟙 _ from (A.onPaths g).map_id _,
      transport_id, transport_id]
    ext
    rfl

/-- The target of (9.11) has one factor for each chosen root. A permutation in that factor commutes
with the transports of all loops at that root. -/
abbrev Centralizers := (j : J) → ↥(Subgroup.centralizer ((holonomy X (D.root j)).carrier))

/-- The identity permutation yields the canonical lift over the visible identity, including empty fibers. -/
private theorem identity_lift :
    ∃ a : Lift X A 1, ∀ v z, (⟨v, z⟩ : State X) = ⟨A.vertexMap 1 v, a.atVertex v z⟩ :=
  lift_of_total X A 1 (changeSubgroup X A).one_mem

/-- Removing the canonical identity lift identifies (9.9) with centralizing the generated holonomy. -/
private theorem root_centralizer_equiv (a₀ : Lift X A 1) :
    ∃ E : RootData X A D 1 ≃ Centralizers X D, ∀ b j,
      (E b j).val = (b.atRoot j).trans (a₀.atVertex (D.root j)).symm := by
  let center (b : RootData X A D 1) (j : J) := (b.atRoot j).trans (a₀.atVertex (D.root j)).symm
  have comm (b : RootData X A D 1) (j : J) :
      center b j ∈ Subgroup.centralizer ((holonomy X (D.root j)).carrier) := by
    change center b j ∈ Subgroup.centralizer (holonomy X (D.root j) : Set _)
    rw [holonomy_generated X D j, Subgroup.centralizer_closure]
    rintro _ ⟨v, w, e, hv, rfl⟩
    ext z
    apply (a₀.atVertex _).injective
    let p := rootLoop D j e hv
    change a₀.atVertex _ (X.transport p ((a₀.atVertex _).symm (b.atRoot j z))) =
      a₀.atVertex _ ((a₀.atVertex _).symm (b.atRoot j (X.transport p z)))
    rw [lift_on_path, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (Equiv.congr_fun (b.intertwines j e hv) z).symm
  let F (b : RootData X A D 1) : Centralizers X D := fun j => ⟨center b j, comm b j⟩
  let I (c : Centralizers X D) : RootData X A D 1 :=
    { atRoot := fun j => (c j).val.trans (a₀.atVertex (D.root j))
      intertwines := by
        intro j v w e hv
        let p := rootLoop D j e hv
        have hc := (c j).property (X.transport p) (show X.transport p ∈ holonomy X _ from ⟨p, rfl⟩)
        ext z
        change a₀.atVertex _ ((c j).val (X.transport p z)) =
          X.transport (A.mapPath 1 p) (a₀.atVertex _ ((c j).val z))
        exact (congrArg (a₀.atVertex _) (Equiv.congr_fun hc z).symm).trans (lift_on_path X A a₀ p _) }
  refine ⟨⟨F, I, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro b
    apply rootData_ext X A D
    intro j
    ext z
    exact (a₀.atVertex _).apply_symm_apply _
  · intro c
    funext j
    apply Subtype.ext
    ext z
    exact (a₀.atVertex _).symm_apply_apply _

/-- Corollary 9.13, equation (9.11). Restriction to the chosen roots identifies the vertical change
group with the product of the centralizers of their holonomy groups. The state equation specifies
the isomorphism at each root. -/
theorem vertical_centralizers :
    ∃ E : Vertical X A ≃* Centralizers X D, ∀ (k : Vertical X A) (j : J) (z : X.fiber (D.root j)),
      k.val.val.2 ⟨D.root j, z⟩ = ⟨D.root j, (E k j).val z⟩ := by
  obtain ⟨a₀, h₀⟩ := identity_lift X A
  obtain ⟨L, hL⟩ := lift_fiber_equivalence X A 1
  obtain ⟨C, hC⟩ := root_centralizer_equiv X A D a₀
  let E : Vertical X A ≃ Centralizers X D := L.symm.trans ((rootEquiv X A D 1).trans C)
  have hE (k : Vertical X A) (j : J) (z : X.fiber (D.root j)) :
      k.val.val.2 ⟨D.root j, z⟩ = ⟨D.root j, (E k j).val z⟩ := by
    let a := L.symm k
    have he : (E k j).val = (a.atVertex _).trans (a₀.atVertex _).symm := hC _ j
    rw [he]
    have h₁ := hL a (D.root j) z
    rw [show L a = k from L.apply_symm_apply _] at h₁
    exact h₁.trans (by simpa using (h₀ (D.root j) ((a₀.atVertex _).symm (a.atVertex _ z))).symm)
  refine ⟨{ E with map_mul' := ?_ }, hE⟩
  intro k l
  funext j
  apply Subtype.ext
  ext z
  apply sigma_mk_injective (i := D.root j)
  exact (hE (k * l) j z).symm.trans
    ((congrArg k.val.val.2 (hE l j z)).trans (hE k j _))

/-- The additional observation after Corollary 9.13 assigns a readout from each state fiber into a
second model over the same path laws. Reading commutes with transport on named edges. -/
structure Observation (O : Model R) where
  read : ∀ v, X.fiber v → O.fiber v
  natural : ∀ {v w : V} (e : v ⟶ w) z, read w (X.edge e z) = O.edge e (read v z)

/-- The observation criterion following Corollary 9.13. Given compatible lifts of the state and
observation models, reading intertwines them at every vertex exactly when it does so at the chosen
roots. -/
theorem observation_iff_at_roots {O : Model R} (ω : Observation X O)
    (g : G) (η : Lift O A g) (a : Lift X A g) :
    (∀ v z, ω.read _ (a.atVertex v z) = η.atVertex v (ω.read v z)) ↔
    ∀ j z, ω.read _ ((rootEquiv X A D g a).atRoot j z) =
      η.atVertex (D.root j) (ω.read (D.root j) z) := by
  have read_path {u v : V} (p : Path R u v) (z : X.fiber u) :
      ω.read v (X.transport p z) = O.transport p (ω.read u z) := by
    apply natural_on_paths X.toSets O.toSets ω.read _ p z
    intro u v e z
    change ω.read v (X.transport (namedEdge R e) z) = O.transport (namedEdge R e) (ω.read u z)
    simpa only [Model.transport_namedEdge] using ω.natural e z
  refine ⟨fun h j => h (D.root j), fun h v z => ?_⟩
  let p := D.path (D.component v) v rfl
  obtain ⟨y, rfl⟩ := (X.transport p).surjective z
  rw [lift_on_path, read_path, read_path, lift_on_path]
  exact congrArg (O.transport (A.mapPath g p)) (h _ y)

/-- The vertical case of the observation criterion following Corollary 9.13. Given the root action
of a kernel element in centralizer coordinates, its state permutation preserves the readout exactly
when each root permutation does. -/
theorem vertical_observation_iff {O : Model R} (ω : Observation X O)
    (k : Vertical X A) (c : Centralizers X D)
    (hc : ∀ j z, k.val.val.2 ⟨D.root j, z⟩ = ⟨D.root j, (c j).val z⟩) :
    (∀ v z, ∃ z' : X.fiber v, k.val.val.2 ⟨v, z⟩ = ⟨v, z'⟩ ∧ ω.read v z' = ω.read v z) ↔
    ∀ j z, ω.read (D.root j) ((c j).val z) = ω.read (D.root j) z := by
  obtain ⟨a₀, h₀⟩ := identity_lift O A
  obtain ⟨L, hL⟩ := lift_fiber_equivalence X A 1
  let a := L.symm k
  have ha (v : V) (z : X.fiber v) :
      k.val.val.2 ⟨v, z⟩ = ⟨A.vertexMap 1 v, a.atVertex v z⟩ := by
    simpa only [a, L.apply_symm_apply] using hL (L.symm k) v z
  have fixed (v : V) (z : X.fiber v) :
      (∃ z' : X.fiber v, k.val.val.2 ⟨v, z⟩ = ⟨v, z'⟩ ∧ ω.read v z' = ω.read v z) ↔
        ω.read _ (a.atVertex v z) = a₀.atVertex v (ω.read v z) := by
    let read (s : State X) : State O := ⟨s.1, ω.read s.1 s.2⟩
    constructor
    · rintro ⟨z', hz', hr⟩
      apply sigma_mk_injective (i := A.vertexMap 1 v)
      exact (congrArg read ((ha v z).symm.trans hz')).trans
        ((congrArg (Sigma.mk v) hr).trans (h₀ v _))
    · intro h
      have hov : observe X (k.val.val.2 ⟨v, z⟩) = v := by rw [ha]; change A.vertexMap 1 v = v; simp
      obtain ⟨z', hz'⟩ := sigma_over X hov
      refine ⟨z', hz', sigma_mk_injective ?_⟩
      exact (congrArg read (hz'.symm.trans (ha v z))).trans
        ((congrArg (Sigma.mk _) h).trans (h₀ v _).symm)
  have root (j : J) (z : X.fiber (D.root j)) :
      (∃ z', k.val.val.2 ⟨D.root j, z⟩ = ⟨D.root j, z'⟩ ∧ ω.read _ z' = ω.read _ z) ↔
        ω.read _ ((c j).val z) = ω.read _ z := by
    rw [hc j z]
    exact ⟨fun ⟨_, h, h'⟩ => (congrArg (ω.read _) (sigma_mk_injective h)).trans h',
      fun h => ⟨_, rfl, h⟩⟩
  refine ⟨fun h j z => (root j z).mp (h _ z), fun h v z => (fixed v z).mpr ?_⟩
  exact (observation_iff_at_roots X A D ω 1 a₀ a).mpr
    (fun j z => (fixed _ z).mp ((root j z).mpr (h j z))) v z

variable (D' : Roots R J)

/-- The comparison in Proposition 9.15 reconstructs the actual lift from the first choice of roots
and paths and evaluates it at the second choice of roots. -/
def changeRoots (g : G) : RootData X A D g ≃ RootData X A D' g :=
  (rootEquiv X A D g).symm.trans (rootEquiv X A D' g)

/-- Equation (9.13) of Proposition 9.15. For each path joining the old and new roots, transport
along the path and its visible image carries the old root bijection to the new one. -/
theorem changeRoots_formula (g : G) (b : RootData X A D g)
    (q : ∀ j, Path R (D.root j) (D'.root j)) (j : J) :
    (changeRoots X A D D' g b).atRoot j =
      ((X.transport (q j)).symm.trans (b.atRoot j)).trans (X.transport (A.mapPath g (q j))) := by
  let a := (rootEquiv X A D g).symm b
  have hr : a.atVertex (D.root j) = b.atRoot j :=
    congrArg (fun d : RootData X A D g => d.atRoot j) ((rootEquiv X A D g).apply_symm_apply b)
  change a.atVertex (D'.root j) = _
  rw [← hr]
  exact (reconstruct_at X A a (q j)).symm

/-- Proposition 9.15. After changing root coordinates, reconstruction with the new choices recovers
the same lift at every vertex. -/
theorem reconstruct_changeRoots (g : G) (b : RootData X A D g) :
    (rootEquiv X A D' g).symm (changeRoots X A D D' g b) = (rootEquiv X A D g).symm b := by
  simp [changeRoots]

/-- The vertical comparison in Proposition 9.15 carries each root-centralizer factor to the new one
by conjugation with transport along a chosen path between the roots. -/
theorem centralizers_changeRoots (q : ∀ j, Path R (D.root j) (D'.root j)) :
    ∃ E : Centralizers X D ≃* Centralizers X D', ∀ b j,
      (E b j).val = ((X.transport (q j)).symm.trans (b j).val).trans (X.transport (q j)) := by
  let C (v : V) := ↥(Subgroup.centralizer ((holonomy X v).carrier))
  let move {v w : V} (p : Path R v w) (b : C v) : C w :=
    ⟨((X.transport p).symm.trans b.val).trans (X.transport p), by
      rintro _ ⟨l, rfl⟩
      have h := b.property _ (show X.transport (p ≫ l ≫ Groupoid.inv p) ∈ holonomy X v from ⟨_, rfl⟩)
      ext z
      have eq := Equiv.congr_fun h ((X.transport p).symm z)
      change X.transport (p ≫ l ≫ Groupoid.inv p) (b.val _) =
        b.val (X.transport (p ≫ l ≫ Groupoid.inv p) _) at eq
      simp only [transport_comp, transport_inv, Equiv.trans_apply, Equiv.apply_symm_apply] at eq
      simpa using congrArg (X.transport p) eq⟩
  have back {v w : V} (p : Path R v w) (b : C v) : move (Groupoid.inv p) (move p b) = b := by
    apply Subtype.ext
    ext z
    simp only [move, Equiv.trans_apply, transport_inv, Equiv.symm_symm,
      Equiv.symm_apply_apply]
  refine ⟨{ toFun := fun b j => move (q j) (b j)
            invFun := fun b j => move (Groupoid.inv (q j)) (b j)
            left_inv := fun b => funext fun j => back _ _
            right_inv := fun b => funext fun j => ?_
            map_mul' := fun b c => funext fun j => ?_ }, fun _ _ => rfl⟩
  · simpa only [Groupoid.inv_eq_inv, IsIso.inv_inv] using back (Groupoid.inv (q j)) (b j)
  · apply Subtype.ext
    ext z
    simp [move]

/-- Root coordinates for an actual change in Proposition 9.15 pair its visible label with the root
data solving (9.9) for that label. -/
abbrev RootChange (D : Roots R J) := Σ g, RootData X A D g

/-- Combine the projection-fiber identification of Proposition 9.14 with reconstruction from Theorem
9.12 to express a change over a fixed visible element in root coordinates. -/
noncomputable def fiberRootEquiv (g : G) : ChangeFiber X A g ≃ RootData X A D g :=
  (Classical.choose (lift_fiber_equivalence X A g)).symm.trans (rootEquiv X A D g)

/-- For the comparison of Proposition 9.15, record the visible label of an actual change and
restrict its lift to the chosen roots. -/
noncomputable def encode (a : Change X A) : RootChange X A D :=
  ⟨projection X A a, fiberRootEquiv X A D _ ⟨a, rfl⟩⟩

/-- For Proposition 9.15, reconstruct the total-state change from a visible label and compatible
root data using the projection-fiber equivalence. -/
noncomputable def decode (b : RootChange X A D) : Change X A :=
  ((fiberRootEquiv X A D b.1).symm b.2).val

/-- The product in the coordinates of Proposition 9.15 is obtained by composing the reconstructed
changes as in (9.12) and recording the resulting root data. -/
noncomputable def rootProduct (b c : RootChange X A D) : RootChange X A D :=
  encode X A D (decode X A D b * decode X A D c)

/-- The coordinate form of the right action in Proposition 9.15 multiplies the reconstructed change
by a vertical element before evaluating at the roots. -/
noncomputable def rootTranslate (b : RootChange X A D) (k : Vertical X A) : RootChange X A D :=
  encode X A D (decode X A D b * k.val)

/-- The comparison in Proposition 9.15 keeps the visible element fixed while replacing root data via
reconstruction and restriction. -/
def compareCoordinates (b : RootChange X A D) : RootChange X A D' :=
  ⟨b.1, changeRoots X A D D' b.1 b.2⟩

/-- Proposition 9.15. Coordinate comparison preserves the visible projection, the product of
changes, and right translation by the same vertical element. -/
theorem compareCoordinates_operations (b c : RootChange X A D) (k : Vertical X A) :
    (compareCoordinates X A D D' b).1 = b.1 ∧
    compareCoordinates X A D D' (rootProduct X A D b c) =
      rootProduct X A D' (compareCoordinates X A D D' b) (compareCoordinates X A D D' c) ∧
    compareCoordinates X A D D' (rootTranslate X A D b k) =
      rootTranslate X A D' (compareCoordinates X A D D' b) k := by
  have de (d : RootChange X A D) : decode X A D' (compareCoordinates X A D D' d) =
      decode X A D d := by
    rcases d with ⟨g, d⟩
    simp [decode, compareCoordinates, fiberRootEquiv, changeRoots]
  have en (a : Change X A) : compareCoordinates X A D D' (encode X A D a) =
      encode X A D' a := by
    simp [encode, compareCoordinates, fiberRootEquiv, changeRoots]
  exact ⟨rfl, by simp only [rootProduct, de, en], by simp only [rootTranslate, de, en]⟩

section Defect

variable {E H : Type*} [Group E] [Group H] (π : E →* H)

/-- The choice at the end of §9.5 selects one preimage of every element under a group homomorphism
and selects the identity over the identity. -/
structure NormalizedSection where
  pick : H → E
  rightInverse : Function.RightInverse pick π
  normalized : pick 1 = 1

variable (s : NormalizedSection π)

/-- For the normalized section at the end of §9.5, compare the product of two chosen lifts with the
chosen lift of the product. Their discrepancy lies in the kernel. -/
def defect (g h : H) : π.ker :=
  ⟨s.pick g * s.pick h * (s.pick (g * h))⁻¹, by
    change π _ = 1
    rw [map_mul, map_mul, map_inv, s.rightInverse g, s.rightInverse h, s.rightInverse (g * h), mul_inv_cancel]⟩

/-- Conjugation by the chosen lift defines the map on kernel elements appearing in the cocycle
equation at the end of §9.5. -/
def conjugate (g : H) (k : π.ker) : π.ker :=
  ⟨s.pick g * k.val * (s.pick g)⁻¹, by
    change π _ = 1
    simp [show π k.val = 1 from k.property]⟩

/-- For the construction at the end of §9.5, surjectivity provides a preimage of each element.
Choose from these fibers and use the identity over the identity. -/
theorem normalizedSection_exists (hπ : Function.Surjective π) : Nonempty (NormalizedSection π) := by
  classical
  refine ⟨⟨fun g => if g = 1 then 1 else (hπ g).choose, ?_, by simp⟩⟩
  intro g
  by_cases h : g = 1
  · simp [h]
  · simpa [h] using (hπ g).choose_spec

/-- The cocycle equation at the end of §9.5 follows from associativity of three chosen lifts, with
the first lift acting on the second defect by conjugation. -/
theorem defect_identity (g h l : H) :
    defect π s g h * defect π s (g * h) l =
      conjugate π s g (defect π s h l) * defect π s g (h * l) := by
  apply Subtype.ext
  simp [defect, conjugate, mul_assoc]

/-- At the end of §9.5 a kernel-valued family changes the selected preimage in each fiber by left
multiplication. Its value at the identity ensures the new section stays normalized. -/
def alter (b : H → π.ker) (hb : b 1 = 1) : NormalizedSection π where
  pick g := (b g).val * s.pick g
  rightInverse g := by simp [map_mul, show π (b g).val = 1 from (b g).property, s.rightInverse g]
  normalized := by simp [hb, s.normalized]

/-- The section-change formula at the end of §9.5 expresses the new defect using the old one,
conjugation by the first chosen lift, and the kernel corrections at the two inputs and their
product. -/
theorem defect_alter (b : H → π.ker) (hb : b 1 = 1) (g h : H) :
    defect π (alter π s b hb) g h =
      b g * conjugate π s g (b h) * defect π s g h * (b (g * h))⁻¹ := by
  apply Subtype.ext
  simp [defect, alter, conjugate, mul_assoc]

/-- The final criterion of §9.5. A homomorphic right inverse exists exactly when one normalized
kernel-valued correction makes every defect of the chosen section equal to the identity. -/
theorem splitting_iff_unit_defects :
    (∃ σ : H →* E, Function.RightInverse σ π) ↔
      ∃ (b : H → π.ker) (hb : b 1 = 1), ∀ g h, defect π (alter π s b hb) g h = 1 := by
  constructor
  · rintro ⟨σ, hσ⟩
    let b (g : H) : π.ker := ⟨σ g * (s.pick g)⁻¹, by
      change π _ = 1
      simp [hσ g, s.rightInverse g]⟩
    have hb : b 1 = 1 := Subtype.ext (by simp [b, s.normalized])
    refine ⟨b, hb, fun g h => Subtype.ext ?_⟩
    simp [defect, alter, b, mul_assoc]
  · rintro ⟨b, hb, h⟩
    let s' := alter π s b hb
    refine ⟨{ toFun := s'.pick, map_one' := s'.normalized, map_mul' := ?_ }, s'.rightInverse⟩
    intro g t
    have eq : s'.pick g * s'.pick t * (s'.pick (g * t))⁻¹ = 1 := congrArg Subtype.val (h g t)
    exact (mul_inv_eq_one.mp eq).symm

end Defect

/-- Empty paths in Definition 9.10 act identically on their vertex fibers. -/
theorem Model.transport_id (v : V) : X.transport (𝟙 (vertex R v)) = Equiv.refl _ :=
  SHIGURE.Holonomy.transport_id X v

/-- In Definition 9.10 transport follows the factors of a path composite in traversal order. -/
theorem Model.transport_comp {u v w : V} (p : Path R u v) (q : Path R v w) :
    X.transport (p ≫ q) = (X.transport p).trans (X.transport q) :=
  SHIGURE.Holonomy.transport_comp X p q

/-- Traversing a path backwards in Definition 9.10 acts by the inverse fiber bijection. -/
theorem Model.transport_inv {u v : V} (p : Path R u v) :
    X.transport (Groupoid.inv p) = (X.transport p).symm :=
  SHIGURE.Holonomy.transport_inv X p

/-- The functor induced by a visible change in Definition 9.10 sends every named path
generator to the image of its edge under the specified graph action. -/
theorem Visible.mapPath_namedEdge (g : G) {u v : V} (e : u ⟶ v) :
    A.mapPath g (namedEdge R e) = namedEdge R (A.edgeMap g e) :=
  map_named A g e

/-- The vertex functions determine a lift satisfying (9.7). -/
@[ext] theorem Lift.ext {g : G} {a b : Lift X A g}
    (h : ∀ v z, a.atVertex v z = b.atVertex v z) : a = b :=
  lift_ext X A h

/-- Equation (9.7) extends from the named edges to every morphism of the path quotient. -/
theorem Lift.natural_path {g : G} (a : Lift X A g) {u v : V} (p : Path R u v) (z : X.fiber u) :
    a.atVertex v (X.transport p z) = X.transport (A.mapPath g p) (a.atVertex u z) :=
  lift_on_path X A a p z

/-- The identity state map has a lift over the visible identity in Definition 9.10.
Its vertex evaluations identify the original fibers with their identity reindexing. -/
theorem identity_lift_exists :
    ∃ a : Lift X A 1, ∀ v z, (⟨v, z⟩ : State X) = ⟨A.vertexMap 1 v, a.atVertex v z⟩ :=
  identity_lift X A

/-- Root evaluations determine data satisfying the intertwining equations (9.9). -/
@[ext] theorem RootData.ext {g : G} {a b : RootData X A D g}
    (h : ∀ j, a.atRoot j = b.atRoot j) : a = b :=
  rootData_ext X A D h

/-- Right multiplication in Proposition 9.14 defines a mathlib action of the opposite kernel.
Its carrier is the actual projection fiber, including a possibly empty fiber. -/
instance changeFiberMulAction (g : G) : MulAction (Vertical X A)ᵐᵒᵖ (ChangeFiber X A g) where
  smul k a := rightTranslate X A a k.unop
  one_smul := rightTranslate_one X A
  mul_smul k l a := (rightTranslate_mul X A a l.unop k.unop).symm

/-- The opposite-kernel scalar acts by the right translation used in the torsor theorem. -/
theorem op_smul_changeFiber {g : G} (k : Vertical X A) (a : ChangeFiber X A g) :
    MulOpposite.op k • a = rightTranslate X A a k := rfl

end SHIGURE.Holonomy
