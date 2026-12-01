import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionBase
import Formal.SHIGURE.Part3.QuotientsSymmetry.HolonomyProtocolSemantics
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-! # The fixed-diagram presentation of the lift fiber

Section 9.5 applies Definition 8.11 to a single arrow with both endpoints
trivialized. For ordinary arrows the invariant is the arrow itself after
transport by these trivializations. Taking the semantic core makes that arrow
an isomorphism. Its naturality on named edges, its two state maps and its
action on observation sorts can then be evaluated in the protocol model.
-/

universe u v w t

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace SHIGURE.ConstrainedChanges

variable {C : Type u} [Category.{v} C]

/-- The subdiagram of the walking arrow consisting of its two endpoints. -/
def arrowEndpointInclusion : Discrete (Fin 2) ⥤ Fin 2 := Discrete.functor id

/-- Fix the source and target of the arrow as a discrete diagram. -/
def arrowEndpointDiagram (P Q : C) : Discrete (Fin 2) ⥤ C :=
  Discrete.functor (ComposableArrows.Mk₁.obj P Q)

/-- Definition 8.11 applied to a single arrow with both ends fixed. -/
abbrev FixedArrowCompletion (P Q : C) :=
  DiagramCompletion arrowEndpointInclusion (arrowEndpointDiagram P Q)

variable {P Q : C}

/-- The original trivialization at either endpoint of an arbitrary completion. -/
def arrowEndpointIso (D : FixedArrowCompletion P Q) (i : Fin 2) :
    D.fst.of.obj i ≅ ComposableArrows.Mk₁.obj P Q i :=
  (fixedIdentification _ _ D).app ⟨i⟩

/-- Read the actual semantic arrow in the coordinates of its fixed endpoints. -/
def fixedCompletionArrow (D : FixedArrowCompletion P Q) : P ⟶ Q :=
  (arrowEndpointIso D 0).inv ≫ (ComposableArrows.hom D.fst.of) ≫ (arrowEndpointIso D 1).hom

/-- Equation (8.2) determines the component at each endpoint. -/
theorem arrowEndpoint_comparison {D E : FixedArrowCompletion P Q} (f : D ⟶ E) (i : Fin 2) :
    f.fst.iso.hom.app i ≫ (arrowEndpointIso E i).hom = (arrowEndpointIso D i).hom :=
  NatTrans.congr_app (congrArg Iso.hom (diagramCompletion_comparison _ _ f)) ⟨i⟩

/-- Both trivializations and the naturality square are needed for invariance. -/
theorem fixedCompletionArrow_comparison {D E : FixedArrowCompletion P Q} (f : D ⟶ E) :
    fixedCompletionArrow D = fixedCompletionArrow E := by
  unfold fixedCompletionArrow
  apply (Iso.inv_comp_eq _).2
  rw [← arrowEndpoint_comparison f 0, Category.assoc, Iso.hom_inv_id_assoc,
    ← arrowEndpoint_comparison f 1]
  exact ComposableArrows.naturality'_assoc f.fst.iso.hom 0 1 (by decide) le_rfl _

/-- A fixed-endpoint comparison is unique because the endpoints exhaust the shape. -/
instance fixedArrowCompletionHomSubsingleton (D E : FixedArrowCompletion P Q) :
    Subsingleton (D ⟶ E) := ⟨fun f g => by
  apply CategoricalPullback.hom_ext _ (Subsingleton.elim _ _)
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  apply (cancel_mono (arrowEndpointIso E i).hom).1
  exact (arrowEndpoint_comparison f i).trans (arrowEndpoint_comparison g i).symm⟩

/-- An ordinary semantic arrow gives the completion with identity trivializations. -/
def arrowToFixedCompletion (a : P ⟶ Q) : FixedArrowCompletion P Q :=
  diagramCompletionObj _ _ (ComposableArrows.mk₁ a) (Discrete.natIso fun _ => Iso.refl _)

/-- Read back the original arrow from the strictly trivialized completion. -/
theorem fixedCompletionArrow_of_arrow (a : P ⟶ Q) :
    fixedCompletionArrow (arrowToFixedCompletion a) = a := by
  change 𝟙 _ ≫ a ≫ 𝟙 _ = a
  simp

/-- The endpoint identifications of Definition 8.11 supply the components comparing a
completion to the canonical arrow with identity trivializations. -/
private def normalization (D : FixedArrowCompletion P Q) :
    D.fst.of ≅ (arrowToFixedCompletion (fixedCompletionArrow D)).fst.of :=
  ComposableArrows.isoMk₁ (arrowEndpointIso D 0) (arrowEndpointIso D 1) (by
    change (ComposableArrows.hom D.fst.of) ≫ (arrowEndpointIso D 1).hom =
      (arrowEndpointIso D 0).hom ≫ (arrowEndpointIso D 0).inv ≫ _
    simp)

/-- The trivializations compare every completion to the one rebuilt from its arrow. -/
def fixedCompletionNormalization (D : FixedArrowCompletion P Q) :
    D ≅ arrowToFixedCompletion (fixedCompletionArrow D) :=
  (Groupoid.isoEquivHom _ _).symm (endpointFiberHom _ _
    (x := D) (y := arrowToFixedCompletion (fixedCompletionArrow D)) ⟨normalization D⟩ (by
      apply Core.hom_ext
      apply NatTrans.ext
      funext i
      obtain ⟨i⟩ := i
      change (normalization D).hom.app i ≫ 𝟙 _ = (arrowEndpointIso D i).hom
      rw [Category.comp_id]
      match i with
      | 0 => rfl
      | 1 => rfl))

/-- Classification of the full fixed-identification groupoid for one ordinary arrow. -/
def fixedArrowCompletionEquivalence (P Q : C) : FixedArrowCompletion P Q ≌ Discrete (P ⟶ Q) where
  functor := { obj D := ⟨fixedCompletionArrow D⟩
               map f := Discrete.eqToHom (fixedCompletionArrow_comparison f) }
  inverse := Discrete.functor arrowToFixedCompletion
  unitIso := NatIso.ofComponents fixedCompletionNormalization (fun _ => Subsingleton.elim _ _)
  counitIso := Discrete.natIso (fun a => eqToIso (congrArg Discrete.mk (fixedCompletionArrow_of_arrow a.as)))
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- Fix two semantic objects and require the completed edge to be an isomorphism. -/
abbrev FixedIsoCompletion (P Q : C) := FixedArrowCompletion (Core.mk P) (Core.mk Q)

/-- The groupoid of fixed-endpoint isomorphisms, including its comparisons. -/
def fixedIsoCompletionEquivalence (P Q : C) : FixedIsoCompletion P Q ≌ Discrete (P ≅ Q) :=
  (fixedArrowCompletionEquivalence (Core.mk P) (Core.mk Q)).trans
    (Discrete.equivalence { toFun := CoreHom.iso, invFun := CoreHom.mk,
                            left_inv := fun _ => rfl, right_inv := fun _ => rfl })

end SHIGURE.ConstrainedChanges

namespace SHIGURE.Holonomy

open SHIGURE.ConstrainedChanges

section Paths

variable {V : Type u} [Quiver.{v} V] {R : Law V} {G : Type t} [Group G]
variable (X : Model.{u,v,w} R) (A : Visible R G) (g : G)

/-- The original path action and its rereading are the fixed protocol endpoints. -/
abbrev ProtocolLiftCompletion := FixedIsoCompletion X.toSets (A.onPaths g ⋙ X.toSets)

/-- Section 9.5. Fixed comparisons recover the discrete groupoid of all lifts. -/
def protocolLiftCompletionEquivalence : ProtocolLiftCompletion X A g ≌ Discrete (Lift X A g) :=
  (fixedIsoCompletionEquivalence _ _).trans (Discrete.equivalence (pathIsoEquiv X A g).symm)

/-- The actual edge commutes with each named step of the original path model. -/
theorem protocolCompletion_namedEdge (D : ProtocolLiftCompletion X A g)
    {v w : V} (e : v ⟶ w) (z : X.fiber v) :
    (fixedCompletionArrow D).iso.hom.app (vertex R w) (X.edge e z) =
      X.edge (A.edgeMap g e) ((fixedCompletionArrow D).iso.hom.app (vertex R v) z) :=
  Equiv.congr_fun (((protocolLiftCompletionEquivalence X A g).functor.obj D).as.natural e) z

/-- The completed edge carries its inverse on every fiber, including empty fibers. -/
theorem protocolCompletion_inverses (D : ProtocolLiftCompletion X A g) (v : V) :
    (∀ z : X.fiber v, (fixedCompletionArrow D).iso.inv.app (vertex R v)
      ((fixedCompletionArrow D).iso.hom.app (vertex R v) z) = z) ∧
    (∀ z : X.fiber (A.vertexMap g v), (fixedCompletionArrow D).iso.hom.app (vertex R v)
      ((fixedCompletionArrow D).iso.inv.app (vertex R v) z) = z) := by
  let a := ((fixedCompletionArrow D).iso.app (vertex R v)).toEquiv
  exact ⟨a.symm_apply_apply, a.apply_symm_apply⟩

/-- Evaluation on states agrees with the permutation in the actual projection fiber. -/
theorem protocolCompletion_changeFiber :
    ∃ E : ProtocolLiftCompletion X A g ≌ Discrete (ChangeFiber X A g),
      ∀ D v z, (E.functor.obj D).as.val.val.2 ⟨v, z⟩ =
        ⟨A.vertexMap g v, (fixedCompletionArrow D).iso.hom.app (vertex R v) z⟩ := by
  obtain ⟨e, he⟩ := lift_fiber_equivalence X A g
  exact ⟨(protocolLiftCompletionEquivalence X A g).trans (Discrete.equivalence e),
    fun D v z => he ((pathIsoEquiv X A g).symm (fixedCompletionArrow D).iso) v z⟩

/-- Read each root directly from the completed edge in its two trivializations. -/
def protocolCompletionRootEquivalence {J : Type*} (roots : Roots R J) :
    ProtocolLiftCompletion X A g ≌ Discrete (RootData X A roots g) :=
  (protocolLiftCompletionEquivalence X A g).trans (Discrete.equivalence (rootEquiv X A roots g))

/-- Root coordinates are the completed edge evaluated at the chosen roots. -/
theorem protocolCompletion_atRoot {J : Type*} (roots : Roots R J)
    (D : ProtocolLiftCompletion X A g) (j : J) (z : X.fiber (roots.root j)) :
    ((protocolCompletionRootEquivalence X A g roots).functor.obj D).as.atRoot j z =
      (fixedCompletionArrow D).iso.hom.app (vertex R (roots.root j)) z := rfl

end Paths

variable {V : Type u} [Quiver.{u} V] {R : Law V} {G : Type t} [Group G]
variable (X : Model.{u,u,u} R) (A : Visible R G) (g : G)

/-- The same construction on the Chapter 2 models includes the observation sorts,
the readout symbols and each named step as primitive declarations. -/
abbrev NamedProtocolLiftCompletion :=
  FixedIsoCompletion (namedModel X) ((visibleInterpretation A g).pullbackModel (namedModel X))

/-- Reading the completed semantic arrow gives all solutions of (9.7). -/
def namedProtocolCompletionEquivalence :
    NamedProtocolLiftCompletion X A g ≌ Discrete (Lift X A g) :=
  (fixedIsoCompletionEquivalence _ _).trans (Discrete.equivalence (interpretedIsoEquiv X A g).symm)

variable (D : NamedProtocolLiftCompletion X A g)

/-- The actual named step in the completed model commutes with the two state components. -/
theorem namedProtocolCompletion_step {v w : V} (e : v ⟶ w) (z : X.fiber v) :
    (fixedCompletionArrow D).iso.hom.hom.onSort (.inl w) (X.edge e z) =
      X.edge (A.edgeMap g e) ((fixedCompletionArrow D).iso.hom.hom.onSort (.inl v) z) :=
  Equiv.congr_fun (((namedProtocolCompletionEquivalence X A g).functor.obj D).as.natural e) z

/-- Both maps in the completed edge are mutual inverses on each state fiber. -/
theorem namedProtocolCompletion_inverses (v : V) :
    (∀ z : X.fiber v, (fixedCompletionArrow D).iso.inv.hom.onSort (.inl v)
      ((fixedCompletionArrow D).iso.hom.hom.onSort (.inl v) z) = z) ∧
    (∀ z : X.fiber (A.vertexMap g v), (fixedCompletionArrow D).iso.hom.hom.onSort (.inl v)
      ((fixedCompletionArrow D).iso.inv.hom.onSort (.inl v) z) = z) := by
  let a := ((namedProtocolCompletionEquivalence X A g).functor.obj D).as.atVertex v
  exact ⟨a.symm_apply_apply, a.apply_symm_apply⟩

/-- The actual observation component of every completed edge implements the
fixed visible action even if there are no states at the vertex. -/
theorem namedProtocolCompletion_observation (v : V) (p : VertexValue v) :
    ((fixedCompletionArrow D).iso.hom.hom.onSort (.inr v) p :
      VertexValue (A.vertexMap g v)).val = A.vertexMap g p.val := by
  rw [p.property]
  exact ((fixedCompletionArrow D).iso.hom.hom.onSort (.inr v) p :
    VertexValue (A.vertexMap g v)).property

/-- The readout square is the completed model map's actual primitive symbol equation. -/
theorem namedProtocolCompletion_readout (v : V) (z : X.fiber v) :
    (fixedCompletionArrow D).iso.hom.hom.onSort (.inr v)
      ((namedModel X).obj.total (.readout v) (Assignment.cons z Assignment.empty)) =
    ((visibleInterpretation A g).pullbackModel (namedModel X)).obj.total (.readout v)
      (Assignment.map ((fixedCompletionArrow D).iso.hom.hom.onSort)
        (Assignment.cons z Assignment.empty)) :=
  (fixedCompletionArrow D).iso.hom.hom.total_comm (.readout v) _

end SHIGURE.Holonomy
