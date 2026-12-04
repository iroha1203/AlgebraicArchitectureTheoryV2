import Formal.SHIGURE.Part3.ConstrainedChanges.StateTransport
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # Coherent families of subset-domain state transports (Proposition 8.18)

The ambient arbitrary-triangle category remains a useful helper. The family
here uses precisely the core of its full subcategory whose domain arrows are
monic. Coefficient maps act on all three state functors and all three arrows.
The selected unit and composition isomorphisms come from the actual strict
restriction equalities, and are assembled into a native pseudofunctor.
-/

universe u v w t

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Functor

/-- Restriction at the identity algebra map is the actual identity action. -/
theorem algebraTransportRestriction_id_eq {k : Type u} [CommRing k] (S : CommAlgCat.{u} k) :
    algebraTransportRestriction (𝟙 S) = 𝟭 (AlgebraTransportGroupoid S) := by
  unfold algebraTransportRestriction
  rw [Under.mapId_eq]
  rfl

/-- Two coefficient restrictions are the actual restriction at their composite. -/
theorem algebraTransportRestriction_comp_eq {k : Type u} [CommRing k]
    {S T U : CommAlgCat.{u} k} (f : S ⟶ T) (g : T ⟶ U) :
    algebraTransportRestriction (f ≫ g) = algebraTransportRestriction f ⋙ algebraTransportRestriction g := by
  unfold algebraTransportRestriction
  rw [Under.mapComp_eq f g]
  rfl

/-- Selected unit comparison of the subset-transport family, rather than an
unselected existence assertion. -/
def algebraTransportUnit {k : Type u} [CommRing k] (S : CommAlgCat.{u} k) :
    algebraTransportRestriction (𝟙 S) ≅ 𝟭 (AlgebraTransportGroupoid S) :=
  eqToIso (algebraTransportRestriction_id_eq S)

/-- Selected composition comparison acts on exactly the restriction functors. -/
def algebraTransportComposition {k : Type u} [CommRing k]
    {S T U : CommAlgCat.{u} k} (f : S ⟶ T) (g : T ⟶ U) :
    algebraTransportRestriction (f ≫ g) ≅ algebraTransportRestriction f ⋙ algebraTransportRestriction g :=
  eqToIso (algebraTransportRestriction_comp_eq f g)

/-- The selected equality-based comparison becomes the same equality comparison in `Cat`. -/
private theorem catIsoMk_eqToIso {A B : Type u} [Category.{v} A] [Category.{v} B]
    {F G : A ⥤ B} (h : F = G) :
    Cat.Hom.isoMk (eqToIso h) = eqToIso (congrArg Functor.toCatHom h) := by
  cases h
  rfl

/-- Read an equality of bundled category isomorphisms without reducing the
natural isomorphisms in the categories under consideration. -/
private theorem toNatIso_of_isoMk_eq {A B : Type u} [Category.{v} A] [Category.{v} B]
    {F G : A ⥤ B} (α : F ≅ G) (β : F.toCatHom ≅ G.toCatHom)
    (h : β = Cat.Hom.isoMk α) : Cat.Hom.toNatIso β = α :=
  (congrArg Cat.Hom.toNatIso h).trans (Cat.Hom.toNatIso_isoMk α)

/-- All subset-domain state transports and all their comparisons form the
native coherent coefficient family of Proposition 8.18. The three proof
arguments are its associativity and two unit coherence equations. -/
def algebraStateTransportFamily (k : Type u) [CommRing k] :
    Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)) Cat.{u + 1, u + 1} :=
  LocallyDiscrete.mkPseudofunctor
    (fun S => Cat.of (AlgebraTransportGroupoid S))
    (fun f => Functor.toCatHom (algebraTransportRestriction f))
    (fun S => Cat.Hom.isoMk (algebraTransportUnit S))
    (fun f g => Cat.Hom.isoMk (algebraTransportComposition f g))
    (by
      intros
      simp only [algebraTransportComposition, catIsoMk_eqToIso, Bicategory.Strict.associator_eqToIso,
        eqToIso.hom, eqToIso.inv, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
        eqToHom_trans])
    (by
      intros
      simp only [algebraTransportComposition, algebraTransportUnit, catIsoMk_eqToIso,
        Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, Bicategory.eqToHom_whiskerRight, eqToHom_trans])
    (by
      intros
      simp only [algebraTransportComposition, algebraTransportUnit, catIsoMk_eqToIso,
        Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, Bicategory.whiskerLeft_eqToHom, eqToHom_trans])

/-- The coherent family has the actual monic-domain groupoid as each fiber. -/
theorem algebraStateTransportFamily_obj (k : Type u) [CommRing k] (S : CommAlgCat.{u} k) :
    (algebraStateTransportFamily k).obj ⟨S⟩ = Cat.of (AlgebraTransportGroupoid S) := rfl

/-- Its action is the actual three-component restriction, not an arbitrary
functor between equivalent objectwise fibers. -/
theorem algebraStateTransportFamily_map (k : Type u) [CommRing k]
    {S T : CommAlgCat.{u} k} (f : S ⟶ T) :
    ((algebraStateTransportFamily k).map f.toLoc).toFunctor = algebraTransportRestriction f := rfl

/-- The family uses the selected unit comparison as its actual pseudofunctor datum. -/
theorem algebraStateTransportFamily_unit (k : Type u) [CommRing k] (S : CommAlgCat.{u} k) :
    Cat.Hom.toNatIso ((algebraStateTransportFamily k).mapId ⟨S⟩) = algebraTransportUnit S := by
  exact toNatIso_of_isoMk_eq (algebraTransportUnit S)
    ((algebraStateTransportFamily k).mapId ⟨S⟩) rfl

/-- The family uses the selected composition comparison as its actual datum. -/
theorem algebraStateTransportFamily_composition (k : Type u) [CommRing k]
    {S T U : CommAlgCat.{u} k} (f : S ⟶ T) (g : T ⟶ U) :
    Cat.Hom.toNatIso ((algebraStateTransportFamily k).mapComp f.toLoc g.toLoc) =
      algebraTransportComposition f g := by
  exact toNatIso_of_isoMk_eq (algebraTransportComposition f g)
    ((algebraStateTransportFamily k).mapComp f.toLoc g.toLoc) rfl

/-- Invertible comparisons themselves restrict in each of their three state
components, retaining the natural domain/inclusion/transport squares. -/
theorem algebraTransportRestriction_comparison_components {k : Type u} [CommRing k]
    {S T : CommAlgCat.{u} k} (f : S ⟶ T) {x y : AlgebraTransportGroupoid S} (γ : x ⟶ y) :
    HEq ((algebraTransportRestriction f).map γ).iso.hom.hom.domain
      (whiskerLeft (Under.map f) γ.iso.hom.hom.domain) ∧
    HEq ((algebraTransportRestriction f).map γ).iso.hom.hom.old
      (whiskerLeft (Under.map f) γ.iso.hom.hom.old) ∧
    HEq ((algebraTransportRestriction f).map γ).iso.hom.hom.new
      (whiskerLeft (Under.map f) γ.iso.hom.hom.new) := by
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]

/-- A natural isomorphism of state-map functors gives the explicit comparison
of their three-component triangle actions. -/
def TransportTriangle.isoOfNatIso {F G : C ⥤ D} (α : F ≅ G) (x : TransportTriangle C) :
    (TransportTriangle.map F).obj x ≅ (TransportTriangle.map G).obj x where
  hom :=
    { domain := (α.app x.domain).hom
      old := (α.app x.old).hom
      new := (α.app x.new).hom
      semantic_comm := (α.hom.naturality x.semantic).symm
      inclusion_comm := (α.hom.naturality x.inclusion).symm
      transport_comm := (α.hom.naturality x.transport.map).symm }
  inv :=
    { domain := (α.app x.domain).inv
      old := (α.app x.old).inv
      new := (α.app x.new).inv
      semantic_comm := (α.inv.naturality x.semantic).symm
      inclusion_comm := (α.inv.naturality x.inclusion).symm
      transport_comm := (α.inv.naturality x.transport.map).symm }
  hom_inv_id := TransportTriangleHom.ext
    (α.app x.domain).hom_inv_id (α.app x.old).hom_inv_id (α.app x.new).hom_inv_id
  inv_hom_id := TransportTriangleHom.ext
    (α.app x.domain).inv_hom_id (α.app x.old).inv_hom_id (α.app x.new).inv_hom_id

/-- A presentation equivalence recovers every admissible domain inclusion,
transport, and comparison through its actual triangle action. -/
def stateTransportPresentationEquivalence (e : C ≌ D) :
    StateTransportGroupoid C ≌ StateTransportGroupoid D where
  functor := stateTransportMap e.functor
  inverse := stateTransportMap e.inverse
  unitIso := NatIso.ofComponents
    (fun x => Core.isoMk (ObjectProperty.isoMk (TransportTriangle.IsSubobject (C := C))
      (X := x.of)
      (Y := ((stateTransportMap e.inverse).obj ((stateTransportMap e.functor).obj x)).of)
      (TransportTriangle.isoOfNatIso e.unitIso x.of.obj))) (by
        intro x y f
        apply Core.hom_ext
        apply ObjectProperty.hom_ext
        apply TransportTriangleHom.ext
        · exact e.unitIso.hom.naturality f.iso.hom.hom.domain
        · exact e.unitIso.hom.naturality f.iso.hom.hom.old
        · exact e.unitIso.hom.naturality f.iso.hom.hom.new)
  counitIso := NatIso.ofComponents
    (fun x => Core.isoMk (ObjectProperty.isoMk (TransportTriangle.IsSubobject (C := D))
      (X := ((stateTransportMap e.functor).obj ((stateTransportMap e.inverse).obj x)).of)
      (Y := x.of)
      (TransportTriangle.isoOfNatIso e.counitIso x.of.obj))) (by
        intro x y f
        apply Core.hom_ext
        apply ObjectProperty.hom_ext
        apply TransportTriangleHom.ext
        · exact e.counitIso.hom.naturality f.iso.hom.hom.domain
        · exact e.counitIso.hom.naturality f.iso.hom.hom.old
        · exact e.counitIso.hom.naturality f.iso.hom.hom.new)
  functor_unitIso_comp x := by
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply TransportTriangleHom.ext
    · exact e.functor_unitIso_comp x.of.obj.domain
    · exact e.functor_unitIso_comp x.of.obj.old
    · exact e.functor_unitIso_comp x.of.obj.new

/-- The selected presentation equivalence uses exactly the native three-state
functor, including its action on all natural comparison maps. -/
theorem stateTransportPresentationEquivalence_functor (e : C ≌ D) :
    (stateTransportPresentationEquivalence e).functor = stateTransportMap e.functor := rfl

/-- After forgetting admissibility, the equivalence is exactly the original
`TransportTriangle.map` core action. -/
theorem stateTransportPresentationEquivalence_forget (e : C ≌ D) :
    (stateTransportPresentationEquivalence e).functor ⋙ stateTransportForget D =
      stateTransportForget C ⋙ (TransportTriangle.map e.functor).core := by
  exact stateTransportMap_forget e.functor

/-- The specified inclusion is recovered under the inverse presentation map
with its original domain and codomain comparison square. -/
theorem stateTransportPresentation_inclusion_recovery (e : C ≌ D) (x : StateTransportGroupoid C) :
    (e.unitIso.app x.of.obj.domain).hom ≫
      ((stateTransportPresentationEquivalence e).inverse.obj
        ((stateTransportPresentationEquivalence e).functor.obj x)).of.obj.inclusion =
      x.of.obj.inclusion ≫ (e.unitIso.app x.of.obj.old).hom := by
  exact (e.unitIso.hom.naturality x.of.obj.inclusion).symm

end SHIGURE.ConstrainedChanges
