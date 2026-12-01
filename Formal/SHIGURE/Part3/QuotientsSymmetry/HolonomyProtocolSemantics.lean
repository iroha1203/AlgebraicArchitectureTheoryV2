import Formal.SHIGURE.Part3.QuotientsSymmetry.HolonomyLifts
import Formal.SHIGURE.Part1.Protocol
import Mathlib.CategoryTheory.HomCongr

/-! # Semantic arrows of a reversible protocol

A change of visible names acts on the execution groupoid and on the generating
protocol vocabulary. The state components of either semantic isomorphism
recover (9.7). At the identity reading, the Chapter 2 fixed-observation
category recovers the vertical changes.

## Implementation notes

The path functors allow distinct universes for vertices, edges and fibers.
The Chapter 2 protocols and signatures use their common universe convention.
The observable at a vertex is the singleton containing that actual vertex.
Its disjoint union therefore reads the vertex projection on total states.
The generating theory declares uniqueness of the observed vertex value at
each vertex. The path equations are imposed in the execution groupoid.
-/

universe u v w t

namespace SHIGURE.Holonomy

open CategoryTheory

section Paths

variable {V : Type u} [Quiver.{v} V] {R : Law V} {G : Type t} [Group G]
variable (X : Model.{u,v,w} R) (A : Visible R G)

/-- Over an arbitrary visible change, (9.7) gives precisely the natural
isomorphisms to the execution functor read along the visible path action. -/
def pathIsoEquiv (g : G) : Lift X A g ≃ (X.toSets ≅ A.onPaths g ⋙ X.toSets) where
  toFun a := NatIso.ofComponents (fun i => (a.atVertex i.as.as).toIso)
    (fun p => funext (a.natural_path X A p))
  invFun f :=
    { atVertex := fun v => (f.app (vertex R v)).toEquiv
      natural := fun {v w} e => Equiv.ext fun z => by
        have h := congrFun (f.hom.naturality (namedEdge R e)) z
        change f.hom.app (vertex R w) (X.transport (namedEdge R e) z) =
          X.transport (A.mapPath g (namedEdge R e)) (f.hom.app (vertex R v) z) at h
        rw [A.mapPath_namedEdge, X.transport_namedEdge, X.transport_namedEdge] at h
        exact h }
  left_inv _ := Lift.ext X A (fun _ _ => rfl)
  right_inv _ := Iso.ext (NatTrans.ext (funext fun _ => rfl))

end Paths

variable {V : Type u} [Quiver.{u} V] {R : Law V} {G : Type t} [Group G]
variable (X : Model.{u,u,u} R) (A : Visible R G)

/-- The sole possible value of the vertex observation at sort `v`. -/
abbrev VertexValue (v : V) := {i : V // i = v}

omit [Quiver V] in
/-- The singleton vertex observation of Definition 9.10 makes every readout square unique. -/
private theorem vertexValue_eq {v : V} (p q : VertexValue v) : p = q :=
  Subtype.ext (p.property.trans q.property.symm)

/-- Reading the current vertex as an observation functor on the presented groupoid. -/
def vertexObservation (R : Law V) : Paths R ⥤ Type u where
  obj i := VertexValue i.as.as
  map {_ j} _ _ := ⟨j.as.as, rfl⟩
  map_id _ := funext fun _ => vertexValue_eq _ _
  map_comp _ _ := rfl

/-- The native Chapter 2 protocol of the descended state functor, equipped
with the readout of the vertex of each state. -/
def executionProtocol : Protocol (vertexObservation R) :=
  Over.mk (Y := X.toSets) {
    app i _ := ⟨i.as.as, rfl⟩
    naturality := fun {_ _} _ => rfl }

/-- Every state-functor automorphism is over the vertex readout, and forgetting
that readout recovers the same automorphism. -/
private def overIsoEquiv : (X.toSets ≅ X.toSets) ≃
    (executionProtocol X ≅ executionProtocol X) where
  toFun f := Over.isoMk f (by ext i z; rfl)
  invFun f := (Over.forget _).mapIso f
  left_inv _ := Iso.ext rfl
  right_inv _ := Iso.ext (Over.OverMorphism.ext rfl)

/-- Vertical lifts are exactly the automorphisms of the native fixed-reduct
model of the execution protocol. The state evaluation includes the vertex tag
so that transport along the identity action on vertex names is explicit. -/
theorem vertical_fixed_model_equivalence :
    let P := Protocol.LawfulAction.toModel (Protocol.toAction (executionProtocol X))
    ∃ E : Lift X A 1 ≃ (P ≅ P), ∀ a v z,
      (⟨v, (FixedModel.Hom.modelHom (E a).hom).hom.onSort (.inl (vertex R v)) z⟩ : State X) =
        ⟨A.vertexMap 1 v, a.atVertex v z⟩ := by
  obtain ⟨a₀, h₀⟩ := identity_lift_exists X A
  let F := pathIsoEquiv X A 1
  let cancel : (X.toSets ≅ A.onPaths 1 ⋙ X.toSets) ≃ (X.toSets ≅ X.toSets) :=
    Iso.isoCongrRight (F a₀).symm
  let M := Cat.equivOfIso (Protocol.modelIso (vertexObservation R))
  let E := ((F.trans cancel).trans (overIsoEquiv X)).trans
    (M.fullyFaithfulFunctor.isoEquiv (X := executionProtocol X) (Y := executionProtocol X))
  refine ⟨E, fun a v z => ?_⟩
  change (⟨v, (a₀.atVertex v).symm (a.atVertex v z)⟩ : State X) = _
  simpa only [Equiv.apply_symm_apply] using h₀ v ((a₀.atVertex v).symm (a.atVertex v z))

/-- The fixed-reduct model reads the given bijection at a named path generator. -/
theorem fixed_model_named_step {v w : V} (e : v ⟶ w) (z : X.fiber v) :
    Protocol.symbolValue
      (Protocol.LawfulAction.toModel (Protocol.toAction (executionProtocol X))).model.obj
      (.step (namedEdge R e)) z = X.edge e z :=
  Equiv.congr_fun (X.transport_namedEdge e) z

/-- Reading a state in the Chapter 2 model gives its total-state observation. -/
theorem fixed_model_readout (v : V) (z : X.fiber v) :
    (Protocol.symbolValue
      (Protocol.LawfulAction.toModel (Protocol.toAction (executionProtocol X))).model.obj
      (.readout (vertex R v)) z : VertexValue v).val = observe X ⟨v, z⟩ := rfl

/-- Every arrow of the fixed-observation category fixes the actual vertex value. -/
theorem fixed_model_observation
    (f : let P := Protocol.LawfulAction.toModel (Protocol.toAction (executionProtocol X)); P ⟶ P)
    (v : V) (p : VertexValue v) :
    ((FixedModel.Hom.modelHom f).hom.onSort (.inr (vertex R v)) p : VertexValue v) = p :=
  FixedModel.Hom.fixes f (vertex R v) p

/-- The graph's named observation action before extending the edges to paths. -/
def vertexAction (V : Type u) [Quiver.{u} V] : V ⥤q Type u where
  obj := VertexValue
  map {_ j} _ _ := ⟨j, rfl⟩

/-- The protocol action on the generating signature records the actual
edge bijections and returns the observed vertex on each state. -/
def namedAction : Protocol.Action (vertexAction V) where
  state := X.fiber
  step e := X.edge e
  observe i _ := ⟨i, rfl⟩

/-- In the generating vocabulary the vertex readout has at most one value
at each vertex sort. The model supplies that value even at an empty state fiber. -/
def namedTheory (V : Type u) [Quiver.{u} V] : Theory.{u} :=
  Protocol.theoryWithLaws (V := V) (fun i : V =>
    ⟨[.inr i, .inr i], .truth, .atom (.eq .here (.there .here))⟩)

/-- The model of the generating vocabulary obtained from the given Law-respecting edge system. -/
def namedModel : SHIGURE.Model (namedTheory V) :=
  ⟨(namedAction X).toStructure, fun _ _ _ => vertexValue_eq _ _⟩

/-- The theory interpretation sends each state and observation sort, edge
symbol, and readout to the one selected by the prescribed graph action. -/
def visibleInterpretation (A : Visible R G) (g : G) : Interpretation (namedTheory V) (namedTheory V) where
  onSort := Sum.map (A.vertexMap g) (A.vertexMap g)
  translation := {
    operation := fun op => match op with
      | .total (.step e) => (Translation.identity (Protocol.signature V)).operation (.total (.step (A.edgeMap g e)))
      | .total (.observation e) => (Translation.identity (Protocol.signature V)).operation (.total (.observation (A.edgeMap g e)))
      | .total (.readout v) => (Translation.identity (Protocol.signature V)).operation (.total (.readout (A.vertexMap g v)))
      | .partialOp p => nomatch p
      | .quantity q => nomatch q
    relation := fun r => nomatch r
    partialDomain := fun p => nomatch p }
  total f := by
    cases f with
    | step e => exact (Interpretation.identity (namedTheory V)).total (.step (A.edgeMap g e))
    | observation e => exact (Interpretation.identity (namedTheory V)).total (.observation (A.edgeMap g e))
    | readout v => exact (Interpretation.identity (namedTheory V)).total (.readout (A.vertexMap g v))
  quantity q := nomatch q
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves i := Derivation.required (T := namedTheory V) (A.vertexMap g i)

/-- The target of a named lift is the actual Part I pullback along the visible interpretation. -/
private noncomputable abbrev reread (g : G) := (visibleInterpretation A g).pullbackModel (namedModel X)

/-- Evaluation of a reinterpreted named step is the specified image edge. -/
theorem interpreted_named_step (g : G) {v w : V} (e : v ⟶ w)
    (xs : Assignment ((visibleInterpretation A g).pullbackModel (namedModel X)).obj.carrier [.inl v]) :
    ((visibleInterpretation A g).pullbackModel (namedModel X)).obj.total (.step e) xs = X.edge (A.edgeMap g e) (xs .here) := by
  letI : IsEmpty (namedTheory V).signature.Partial := ⟨fun p => nomatch p⟩
  let I := visibleInterpretation A g
  let B := namedModel X
  let t := I.translation.operation (.total (.step e))
  let ys := xs.mapSorts (X := B.obj.carrier) I.onSort
  apply Term.evaluates_unique B.obj t ys
  · exact Interpretation.evaluates_definedValue B.obj t ys ((I.total _).sound _ B.property _ trivial)
  · exact Term.evaluates_totalValue B.obj t ys

/-- The lift acts on the original model as an arrow to the actual interpretation pullback. -/
private noncomputable def interpretedMap {g : G} (a : Lift X A g) :
    StructureMap (namedModel X).obj (reread X A g).obj where
  onSort
    | .inl i => a.atVertex i
    | .inr i => fun _ => ⟨A.vertexMap g i, rfl⟩
  total_comm f xs := by
    cases f with
    | step e =>
      rw [interpreted_named_step]
      exact Equiv.congr_fun (a.natural e) (xs .here)
    | observation e => exact vertexValue_eq _ _
    | readout i => exact vertexValue_eq _ _
  relation_mem r := nomatch r
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  quantity_comm q := nomatch q

/-- Fiberwise bijectivity and the singleton readout lift the named state map to a model
isomorphism in Definition 9.10, without a separate observation-preservation premise. -/
private noncomputable def interpretedIso {g : G} (a : Lift X A g) :
    namedModel X ≅ reread X A g := by
  let f := interpretedMap X A a
  let i := f.iso_of_bijective_reflects (fun s => by
    cases s with
    | inl v => exact (a.atVertex v).bijective
    | inr v => exact ⟨fun _ _ _ => vertexValue_eq _ _, fun p => ⟨⟨v, rfl⟩, vertexValue_eq _ _⟩⟩)
    (fun r => nomatch r) (fun p => nomatch p)
  exact (namedTheory V).modelProperty.fullyFaithfulι.preimageIso i

/-- Reading state components of an interpreted isomorphism recovers exactly
the fiber equivalences and their generator squares. -/
noncomputable def interpretedIsoEquiv (g : G) : Lift X A g ≃
    (namedModel X ≅ (visibleInterpretation A g).pullbackModel (namedModel X)) where
  toFun := interpretedIso X A
  invFun f :=
    { atVertex := fun v => Structure.isoComponent ((namedTheory V).modelProperty.ι.mapIso f) (.inl v)
      natural := fun {v w} e => Equiv.ext fun z => by
        have h := f.hom.hom.total_comm (.step e) (Assignment.cons z Assignment.empty)
        rw [interpreted_named_step] at h
        exact h }
  left_inv _ := Lift.ext X A (fun _ _ => rfl)
  right_inv _ := Iso.ext (SHIGURE.Model.hom_ext fun s x => by
    cases s with
    | inl v => rfl
    | inr v => exact vertexValue_eq _ _)

/-- The semantic isomorphism sends the read vertex to its prescribed image,
including vertices with empty state fibers. -/
theorem interpreted_observation {g : G} (a : Lift X A g) (v : V) (p : VertexValue v) :
    (((interpretedIsoEquiv X A g a).hom.hom.onSort (.inr v) p : VertexValue (A.vertexMap g v))).val =
      A.vertexMap g p.val := by
  rw [p.property]
  exact ((interpretedIsoEquiv X A g a).hom.hom.onSort (.inr v) p : VertexValue (A.vertexMap g v)).property

/-- The total-state correspondence and the native model isomorphism agree
on every actual state, with its renamed vertex and state value. -/
theorem interpreted_total_equivalence (g : G) :
    ∃ E : (namedModel X ≅ (visibleInterpretation A g).pullbackModel (namedModel X)) ≃
      {f : Equiv.Perm (State X) // Preserves X A g f},
      ∀ i v z, (E i).val ⟨v, z⟩ =
        ⟨A.vertexMap g v, i.hom.hom.onSort (.inl v) z⟩ := by
  obtain ⟨T, hT⟩ := lift_total_equivalence X A g
  exact ⟨(interpretedIsoEquiv X A g).symm.trans T,
    fun i v z => hT ((interpretedIsoEquiv X A g).symm i) v z⟩

end SHIGURE.Holonomy
