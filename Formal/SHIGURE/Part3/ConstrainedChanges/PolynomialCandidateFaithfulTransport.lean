import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullbackPseudofunctor

/-! # Reflecting coherence of coefficient changes in Theorem 8.6

## Implementation notes

Definition 8.5 retains both the translation and the entire comparison.
In Theorem 8.6 one can therefore detect equality on these data, or by
faithful evaluation of recorded matrices. The theorem below applies to
either test. The target family already has coherent coefficient changes.
The source supplies its actual functors and the two comparison isomorphisms
to be tested, together with the single-arrow evaluation squares.

The two equations are the unit and composition equations of FamilyComparison.
They specify the images of the proposed comparisons. To prove the two
triangles and the pentagon we postcompose with the evaluation squares,
use naturality to move the images through them, and apply the corresponding
law in the target. Faithfulness reflects the resulting equalities.
-/

universe b h v u w z
noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Bicategory

variable {C : Type b} [Category.{h} C]

/-- To test coefficient changes of Theorem 8.6 in a coherent family G, keep
the given functors on the fibers D of Definition 8.5 and specify how their
unit and compositor evaluate. The higher coherence laws are derived below. -/
structure FaithfulTransport (G : Pseudofunctor (LocallyDiscrete C) Cat.{v,u})
    (D : C → Cat.{w,z}) where
  /-- Theorem 8.6 uses a specified pullback or re-extraction for each base map. -/
  map {a b : C} (f : a ⟶ b) : D a ⥤ D b
  /-- Compare the identity coefficient change in Theorem 8.6 to the original data. -/
  mapId (a : C) : map (𝟙 a) ≅ 𝟭 (D a)
  /-- Compare one composite change in Theorem 8.6 to the two successive changes. -/
  mapComp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) : map (f ≫ g) ≅ map f ⋙ map g
  /-- Read the comparisons of Definition 8.5 in the target family of Theorem 8.6. -/
  app (a : C) : D a ⥤ G.obj ⟨a⟩
  /-- Uniqueness of comparison recovery in Theorem 8.6 detects equality in each fiber. -/
  faithful (a : C) : (app a).Faithful
  /-- The one-step naturality square of Theorem 8.6 for every coefficient map. -/
  naturality {a b : C} (f : a ⟶ b) : map f ⋙ app b ≅ app a ⋙ (G.map f.toLoc).toFunctor
  /-- The identification at the identity in Theorem 8.6 reads as the target unit. -/
  unit (a : C) (x : D a) :
    (naturality (𝟙 a)).hom.app x ≫ (G.mapId ⟨a⟩).hom.toNatTrans.app ((app a).obj x) =
      (app a).map ((mapId a).hom.app x)
  /-- The two-step identification of Theorem 8.6 agrees under evaluation
  with the target compositor and the two prescribed one-step squares. -/
  composition {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (x : D a) :
    (naturality (f ≫ g)).hom.app x ≫
        (G.mapComp f.toLoc g.toLoc).hom.toNatTrans.app ((app a).obj x) =
      (app c).map ((mapComp f g).hom.app x) ≫
        (naturality g).hom.app ((map f).obj x) ≫
        (G.map g.toLoc).toFunctor.map ((naturality f).hom.app x)

namespace FaithfulTransport

variable {G : Pseudofunctor (LocallyDiscrete C) Cat.{v,u}} {D : C → Cat.{w,z}}
    (t : FaithfulTransport G D) {a b c d : C}

/-- In Theorem 8.6 equal coefficient maps give the same evaluation square.
This retains the actual equality transport used by LocallyDiscrete. -/
private theorem alongEquality {f g : a ⟶ b} (e : f = g) (x : D a) :
    (t.app b).map
        ((eqToHom (congrArg (fun k => (t.map k).toCatHom) e)).toNatTrans.app x) ≫
      (t.naturality g).hom.app x =
    (t.naturality f).hom.app x ≫
      (G.map₂ (eqToHom (congrArg (fun k : a ⟶ b => k.toLoc) e))).toNatTrans.app
        ((t.app a).obj x) := by
  subst g
  simp

/-- In Theorem 8.6 a comparison in the original fiber passes through a
single coefficient square by naturality, including a unit or compositor. -/
private theorem alongMap (f : a ⟶ b) {x y : D a} (p : x ⟶ y) :
    (t.app b).map ((t.map f).map p) ≫ (t.naturality f).hom.app y =
      (t.naturality f).hom.app x ≫ (G.map f.toLoc).toFunctor.map ((t.app a).map p) :=
  (t.naturality f).hom.naturality p

/-- Inserting the identity before a coefficient map of Theorem 8.6
gives the left triangle by the unit equation in the source fiber. -/
private theorem left (f : a ⟶ b) (x : D a) :
    (t.mapComp (𝟙 a) f).hom.app x ≫ (t.map f).map ((t.mapId a).hom.app x) =
      (eqToHom (congrArg (fun k => (t.map k).toCatHom) (Category.id_comp f))).toNatTrans.app x := by
  letI := t.faithful b
  apply (t.app b).map_injective
  apply (cancel_mono ((t.naturality f).hom.app x)).mp
  rw [Functor.map_comp, Category.assoc, t.alongMap f (y := x) ((t.mapId a).hom.app x),
    ← t.unit, Functor.map_comp, ← reassoc_of% (t.composition (𝟙 a) f x),
    t.alongEquality (Category.id_comp f) x]
  have law := congrArg (fun η => η.toNatTrans.app ((t.app a).obj x))
    (G.map₂_left_unitor f.toLoc).symm
  simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app,
    eqToHom_refl, Category.comp_id] at law
  exact congrArg (fun p => (t.naturality (𝟙 a ≫ f)).hom.app x ≫ p) law

/-- Inserting the identity after a coefficient map of Theorem 8.6
uses naturality of the target unit to obtain the right triangle. -/
private theorem right (f : a ⟶ b) (x : D a) :
    (t.mapComp f (𝟙 b)).hom.app x ≫ (t.mapId b).hom.app ((t.map f).obj x) =
      (eqToHom (congrArg (fun k => (t.map k).toCatHom) (Category.comp_id f))).toNatTrans.app x := by
  letI := t.faithful b
  apply (t.app b).map_injective
  apply (cancel_mono ((t.naturality f).hom.app x)).mp
  have n : (G.mapId ⟨b⟩).hom.toNatTrans.app ((t.app b).obj ((t.map f).obj x)) ≫
        (t.naturality f).hom.app x =
      (G.map (𝟙 b).toLoc).toFunctor.map ((t.naturality f).hom.app x) ≫
        (G.mapId ⟨b⟩).hom.toNatTrans.app ((G.map f.toLoc).toFunctor.obj ((t.app a).obj x)) :=
    ((G.mapId ⟨b⟩).hom.toNatTrans.naturality ((t.naturality f).hom.app x)).symm
  rw [Functor.map_comp, ← t.unit, Category.assoc, Category.assoc, n,
    ← reassoc_of% (t.composition f (𝟙 b) x), t.alongEquality (Category.comp_id f) x]
  have law := congrArg (fun η => η.toNatTrans.app ((t.app a).obj x))
    (G.map₂_right_unitor f.toLoc).symm
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app,
    eqToHom_refl, Category.comp_id] at law
  exact congrArg (fun p => (t.naturality (f ≫ 𝟙 b)).hom.app x ≫ p) law

/-- Three coefficient changes of Theorem 8.6 give a pentagon. Cancel the
same three evaluation comparisons on both sides and use associativity in G. -/
private theorem pentagon (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (x : D a) :
    (t.mapComp (f ≫ g) h).hom.app x ≫ (t.map h).map ((t.mapComp f g).hom.app x) =
      (eqToHom (congrArg (fun k => (t.map k).toCatHom) (Category.assoc f g h))).toNatTrans.app x ≫
        (t.mapComp f (g ≫ h)).hom.app x ≫ (t.mapComp g h).hom.app ((t.map f).obj x) := by
  letI := t.faithful d
  apply (t.app d).map_injective
  apply (cancel_mono ((t.naturality h).hom.app ((t.map g).obj ((t.map f).obj x)))).mp
  apply (cancel_mono ((G.map h.toLoc).toFunctor.map
    ((t.naturality g).hom.app ((t.map f).obj x)))).mp
  apply (cancel_mono ((G.map h.toLoc).toFunctor.map
    ((G.map g.toLoc).toFunctor.map ((t.naturality f).hom.app x)))).mp
  have n : (G.mapComp g.toLoc h.toLoc).hom.toNatTrans.app ((t.app b).obj ((t.map f).obj x)) ≫
        (G.map h.toLoc).toFunctor.map
          ((G.map g.toLoc).toFunctor.map ((t.naturality f).hom.app x)) =
      (G.map (g ≫ h).toLoc).toFunctor.map ((t.naturality f).hom.app x) ≫
        (G.mapComp g.toLoc h.toLoc).hom.toNatTrans.app
          ((G.map f.toLoc).toFunctor.obj ((t.app a).obj x)) :=
    ((G.mapComp g.toLoc h.toLoc).hom.toNatTrans.naturality ((t.naturality f).hom.app x)).symm
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (t.alongMap h ((t.mapComp f g).hom.app x)),
    ← (G.map h.toLoc).toFunctor.map_comp, ← (G.map h.toLoc).toFunctor.map_comp,
    ← t.composition f g x, Functor.map_comp,
    ← reassoc_of% (t.composition (f ≫ g) h x), Functor.map_comp,
    ← reassoc_of% (t.composition g h ((t.map f).obj x)), n,
    ← reassoc_of% (t.composition f (g ≫ h) x),
    reassoc_of% (t.alongEquality (Category.assoc f g h) x)]
  have law := congrArg (fun η => η.toNatTrans.app ((t.app a).obj x))
    (G.mapComp_assoc_left_hom f.toLoc g.toLoc h.toLoc)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
    Cat.associator_inv_app, eqToHom_refl, Category.comp_id] at law
  exact congrArg (fun p => (t.naturality ((f ≫ g) ≫ h)).hom.app x ≫ p) law

/-- The coefficient action of Theorem 8.6 with the specified unit and
compositor. Faithfulness of evaluation on the comparisons of Definition 8.5
supplies the three laws required by the pseudofunctor constructor. -/
def family : Pseudofunctor (LocallyDiscrete C) Cat.{w,z} :=
  LocallyDiscrete.mkPseudofunctor D
    (fun f => (t.map f).toCatHom)
    (fun a => Cat.Hom.isoMk (t.mapId a))
    (fun f g => Cat.Hom.isoMk (t.mapComp f g))
    (by
      intro a b c d f g h
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      change (t.mapComp (f ≫ g) h).hom.app x ≫ (t.map h).map ((t.mapComp f g).hom.app x) ≫
        𝟙 _ ≫ (t.mapComp g h).inv.app ((t.map f).obj x) ≫ (t.mapComp f (g ≫ h)).inv.app x = _
      rw [Category.id_comp, reassoc_of% (t.pentagon f g h x), Iso.hom_inv_id_app_assoc,
        Iso.hom_inv_id_app]
      exact Category.comp_id _)
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      change (t.mapComp (𝟙 a) f).hom.app x ≫ (t.map f).map ((t.mapId a).hom.app x) ≫ 𝟙 _ = _
      rw [Category.comp_id]
      exact t.left f x)
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      change (t.mapComp f (𝟙 b)).hom.app x ≫ (t.mapId b).hom.app ((t.map f).obj x) ≫ 𝟙 _ = _
      rw [Category.comp_id ((t.mapId b).hom.app ((t.map f).obj x))]
      exact t.right f x)

/-- For Theorem 8.6 the resulting pseudonatural evaluation retains the
specified comparison on every base arrow and the original fiber functors. -/
def comparison : FamilyComparison t.family G where
  app := t.app
  naturality := t.naturality
  unit := t.unit
  composition := t.composition

end FaithfulTransport
end SHIGURE.ConstrainedChanges
