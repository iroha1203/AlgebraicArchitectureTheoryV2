import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Formal.SHIGURE.Part2.Quotient.SchemePointComparisons

/-! # The actual scheme groupoid of a represented atlas relation

The full representation of the original two-fiber product supplies its
universal arrow and the classifying maps on all scheme tests. The groupoid
maps are constructed from these classifying maps.

## Implementation notes
The representation is used through its specified equivalence, unit, counit,
and map over the atlas. Functor calculations are first proved for arbitrary
transformations and objects, before applying them to the atlas relation.
-/

noncomputable section
namespace SHIGURE.StackGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Pseudofunctor.StrongTrans
attribute [local instance] uliftCategory
universe u

/-- Evaluating an invertible modification at a scheme gives a natural isomorphism of fiber functors. -/
private def modificationIsoAt {F H : SchemePF.{u}} {f g : F.StrongTrans H}
    (e : TransIso f g) (Y : Scheme.{u}) :
    (f.app (.mk (op Y))).toFunctor ≅ (g.app (.mk (op Y))).toFunctor where
  hom := (e.hom.as.app (.mk (op Y))).toNatTrans
  inv := (e.inv.as.app (.mk (op Y))).toNatTrans
  hom_inv_id := by
    have h := congrArg (fun m => (m.as.app (.mk (op Y))).toNatTrans) e.hom_inv_id
    exact h
  inv_hom_id := by
    have h := congrArg (fun m => (m.as.app (.mk (op Y))).toNatTrans) e.inv_hom_id
    exact h

/-- The equivalence unit identifies a fiber object with its image under the forward functor followed by the inverse. -/
private def equivalenceUnitAt {F H : SchemePF.{u}}
    (e : Bicategory.Equivalence F H) (Y : Scheme.{u}) (z : Fiber F Y) :
    z ≅ (e.inv.app (.mk (op Y))).toFunctor.obj
      ((e.hom.app (.mk (op Y))).toFunctor.obj z) :=
  (modificationIsoAt e.unit Y).app z

/-- The equivalence counit identifies the inverse-then-forward image with the original fiber object. -/
private def equivalenceCounitAt {F H : SchemePF.{u}}
    (e : Bicategory.Equivalence F H) (Y : Scheme.{u}) (z : Fiber H Y) :
    (e.hom.app (.mk (op Y))).toFunctor.obj
      ((e.inv.app (.mk (op Y))).toFunctor.obj z) ≅ z :=
  (modificationIsoAt e.counit Y).app z

/-- An arrow in a represented scheme fiber forces equality of its underlying scheme maps. -/
private theorem represented_hom_eq {X Y : Scheme.{u}}
    {a b : Fiber (representedScheme X) Y} (f : a ⟶ b) : a.down.as = b.down.as :=
  Discrete.eq_of_hom f

/-- Equality of the underlying scheme maps identifies the lifted discrete fiber objects. -/
private theorem represented_obj_eq {X Y : Scheme.{u}}
    {a b : Fiber (representedScheme X) Y} (h : a.down.as = b.down.as) : a = b :=
  ULift.ext _ _ (Discrete.ext h)

/-- Restriction in a represented scheme fiber precomposes the represented map with the test morphism. -/
private theorem represented_map_obj {X Y Z : Scheme.{u}} (f : Z ⟶ Y)
    (a : Fiber (representedScheme X) Y) :
    (((representedScheme X).map f.op.toLoc).toFunctor.obj a).down.as =
      f ≫ a.down.as := rfl

namespace SchemeRepresentationOver
variable {T : Scheme.{u}} {H : SchemePF.{u}}
  {q : H.StrongTrans (representedScheme T)} (R : SchemeRepresentationOver H q)

/-- A represented scheme map gives its original point in the represented fiber. -/
def point {Y : Scheme.{u}} (f : Y ⟶ R.total) : Fiber H Y :=
  (R.equivalence.hom.app (.mk (op Y))).toFunctor.obj ⟨⟨f⟩⟩

/-- The actual universal point is the identity point under the representation. -/
def universal : Fiber H R.total := R.point (𝟙 R.total)

/-- The specified inverse representation classifies every original fiber object. -/
def classify {Y : Scheme.{u}} (z : Fiber H Y) : Y ⟶ R.total :=
  ((R.equivalence.inv.app (.mk (op Y))).toFunctor.obj z).down.as

/-- The unit of the specified representation recovers each original scheme map. -/
theorem classify_point {Y : Scheme.{u}} (f : Y ⟶ R.total) :
    R.classify (R.point f) = f :=
  (represented_hom_eq (equivalenceUnitAt R.equivalence Y ⟨⟨f⟩⟩).hom).symm

/-- The actual identity point is classified by the identity scheme map. -/
theorem classify_universal : R.classify R.universal = 𝟙 R.total :=
  R.classify_point (𝟙 R.total)

/-- Isomorphic original fiber objects have the same actual classifying map. -/
theorem classify_eq_of_iso {Y : Scheme.{u}} {z w : Fiber H Y} (e : z ≅ w) :
    R.classify z = R.classify w :=
  represented_hom_eq ((R.equivalence.inv.app (.mk (op Y))).toFunctor.map e.hom)

/-- The inverse representation's naturality is actual precomposition of maps. -/
theorem classify_pullback {Y Z : Scheme.{u}} (f : Z ⟶ Y) (z : Fiber H Y) :
    R.classify ((H.map f.op.toLoc).toFunctor.obj z) = f ≫ R.classify z := by
  have h := represented_hom_eq
    ((R.equivalence.inv.naturality f.op.toLoc).hom.toNatTrans.app z)
  exact h.trans (represented_map_obj f _)

/-- Equality of actual classifying maps gives an isomorphism of the full
original fiber objects, using both specified representation counits. -/
def isoOfClassifyEq {Y : Scheme.{u}} {z w : Fiber H Y}
    (h : R.classify z = R.classify w) : z ≅ w :=
  (equivalenceCounitAt R.equivalence Y z).symm ≪≫
    (R.equivalence.hom.app (.mk (op Y))).toFunctor.mapIso
      (eqToIso (represented_obj_eq h)) ≪≫
        equivalenceCounitAt R.equivalence Y w

/-- Every original fiber object is the actual pullback of the universal
point along its classifying map. No family of classifiers is an input. -/
def universalPullbackIso {Y : Scheme.{u}} (z : Fiber H Y) :
    (H.map (R.classify z).op.toLoc).toFunctor.obj R.universal ≅ z :=
  R.isoOfClassifyEq (by rw [R.classify_pullback, R.classify_universal, Category.comp_id])

/-- The same normalization applies to the originally given scheme map. -/
def pointPullbackIso {Y : Scheme.{u}} (f : Y ⟶ R.total) :
    (H.map f.op.toLoc).toFunctor.obj R.universal ≅ R.point f :=
  R.isoOfClassifyEq (by
    rw [R.classify_pullback, R.classify_universal, R.classify_point, Category.comp_id])

/-- The specified modification over the base computes each represented point. -/
theorem point_projection {Y : Scheme.{u}} (f : Y ⟶ R.total) :
    ((q.app (.mk (op Y))).toFunctor.obj (R.point f)).down.as = f ≫ R.projection :=
  represented_hom_eq ((R.over.hom.as.app (.mk (op Y))).toNatTrans.app ⟨⟨f⟩⟩)

/-- Classification commutes with the original base projection on all tests. -/
theorem classify_projection {Y : Scheme.{u}} (z : Fiber H Y) :
    R.classify z ≫ R.projection = ((q.app (.mk (op Y))).toFunctor.obj z).down.as :=
  (R.point_projection (R.classify z)).symm.trans
    (represented_hom_eq ((q.app (.mk (op Y))).toFunctor.map
      (equivalenceCounitAt R.equivalence Y z).hom))

/-- The representation over the base retains the projection of its actual
universal point as the original native scheme projection. -/
theorem universal_projection :
    ((q.app (.mk (op R.total))).toFunctor.obj R.universal).down.as = R.projection := by
  have h := represented_hom_eq
    ((R.over.hom.as.app (.mk (op R.total))).toNatTrans.app ⟨⟨𝟙 R.total⟩⟩)
  change ((q.app (.mk (op R.total))).toFunctor.obj R.universal).down.as =
    𝟙 R.total ≫ R.projection at h
  exact h.trans (Category.id_comp _)

end SchemeRepresentationOver
/-- Arrows between lifted discrete objects are unique whenever they exist. -/
private instance liftedDiscreteHomSubsingleton {A : Type u}
    (a b : ULift.{u+1} (Discrete A)) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (a.down ⟶ b.down))

/-- A morphism in an iso-comma category with discrete source categories forces equality of both objects and their comparison arrows. -/
private theorem discreteComma_obj_eq {A B : Type u} {C : Type*} [Category C]
    {L : ULift.{u+1} (Discrete A) ⥤ C} {P : ULift.{u+1} (Discrete B) ⥤ C}
    {z w : IsoComma L P} (f : z ⟶ w) : z = w := by
  obtain ⟨⟨a, b, α⟩, hα⟩ := z
  obtain ⟨⟨c, d, β⟩, hβ⟩ := w
  have ha : a = c := ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom f.hom.left))
  have hb : b = d := ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom f.hom.right))
  subst c
  subst d
  have hl : f.hom.left = 𝟙 a := Subsingleton.elim _ _
  have hr : f.hom.right = 𝟙 b := Subsingleton.elim _ _
  have h := f.hom.w
  rw [hl, hr, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at h
  cases h
  rfl

namespace AtlasGroupoid
variable (F : SchemePF.{u}) {X : Scheme.{u}} (x : Fiber F X)

/-- The actual self two-fiber of the atlas point. -/
abbrev Relation := twoFiberProduct (schemePoint F x) (schemePoint F x)

/-- A genuine scheme representation of that full two-fiber, over its right leg. -/
abbrev Representation := SchemeRepresentationOver (Relation F x)
  (twoFiberProjection₂ (schemePoint F x) (schemePoint F x))

variable {F x} (R : Representation F x)

/-- Actual arrows of the atlas relation are determined by any comma morphism. -/
theorem relation_obj_eq {Y : Scheme.{u}} {z w : Fiber (Relation F x) Y}
    (f : z ⟶ w) : z = w := discreteComma_obj_eq f

/-- Classification is injective on the actual relation objects, retaining
both original scheme legs and the entire original comparison arrow. -/
theorem classify_injective {Y : Scheme.{u}} :
    Function.Injective (fun z : Fiber (Relation F x) Y => R.classify z) := by
  intro z w h
  exact relation_obj_eq (R.isoOfClassifyEq h).hom

/-- The classifying map pulls back the original universal relation point exactly. -/
theorem universal_pullback {Y : Scheme.{u}} (z : Fiber (Relation F x) Y) :
    ((Relation F x).map (R.classify z).op.toLoc).toFunctor.obj R.universal = z :=
  relation_obj_eq (R.universalPullbackIso z).hom

/-- The source is the original left leg of the universal relation. -/
def source : R.total ⟶ X := R.universal.obj.left.down.as

/-- The target is the native projection in the actual representation over X. -/
def target : R.total ⟶ X := R.projection

/-- The specified over-modification identifies the universal right leg
with the native target; it is used in the universal comparison itself. -/
theorem universal_right : R.universal.obj.right.down.as = target R :=
  R.universal_projection

/-- The actual universal structural isomorphism, with target normalized
by the representation's over-modification. -/
def universalIso : (F.map (source R).op.toLoc).toFunctor.obj x ≅
    (F.map (target R).op.toLoc).toFunctor.obj x := by
  letI : IsIso R.universal.obj.hom := R.universal.property
  exact asIso R.universal.obj.hom ≪≫
    eqToIso (congrArg (fun g : R.total ⟶ X => (F.map g.op.toLoc).toFunctor.obj x) (universal_right R))

/-- An ordinary pair of atlas maps and an actual structural isomorphism
is an object of the original full two-fiber. -/
def point {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x) :
    Fiber (Relation F x) Y :=
  ⟨⟨⟨⟨a⟩⟩, ⟨⟨b⟩⟩, α.hom⟩, inferInstance⟩

/-- The universal all-scheme classifying map is generated by the actual
inverse of the given scheme representation. -/
def classify {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x) :
    Y ⟶ R.total := R.classify (point a b α)

/-- The target of every actual classifying map is its original second leg. -/
theorem classify_target {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x) :
    classify R a b α ≫ target R = b :=
  R.classify_projection (point a b α)

/-- Pull an original structural isomorphism along an arbitrary scheme map. -/
def pullIso {Y Z : Scheme.{u}} {a b : Y ⟶ X}
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Z ⟶ Y) (ga gb : Z ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    (F.map ga.op.toLoc).toFunctor.obj x ≅ (F.map gb.op.toLoc).toFunctor.obj x :=
  (Cat.Hom.toNatIso (F.mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc
    (congrArg (fun k => k.op.toLoc) ha))).app x ≪≫
  (F.map g.op.toLoc).toFunctor.mapIso α ≪≫
  ((Cat.Hom.toNatIso (F.mapComp' b.op.toLoc g.op.toLoc gb.op.toLoc
    (congrArg (fun k => k.op.toLoc) hb))).app x).symm

/-- The forward comparison is the actual pseudofunctor hom pullback. -/
theorem pullIso_hom {Y Z : Scheme.{u}} {a b : Y ⟶ X}
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Z ⟶ Y) (ga gb : Z ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    (pullIso α g ga gb ha hb).hom = pullHom α.hom g ga gb ha hb := rfl

/-- Every original relation object is its pair of scheme legs and its
original invertible comparison, rather than a new presentation. -/
def arrowIso {Y : Scheme.{u}} (z : Fiber (Relation F x) Y) :
    (F.map z.obj.left.down.as.op.toLoc).toFunctor.obj x ≅
      (F.map z.obj.right.down.as.op.toLoc).toFunctor.obj x := by
  letI : IsIso z.obj.hom := z.property
  exact asIso z.obj.hom

/-- The point constructor recovers every original relation object. -/
theorem point_eta {Y : Scheme.{u}} (z : Fiber (Relation F x) Y) :
    point z.obj.left.down.as z.obj.right.down.as (arrowIso z) = z := by
  obtain ⟨⟨⟨⟨a⟩⟩, ⟨⟨b⟩⟩, h⟩, hh⟩ := z
  rfl

/-- Equality of comma objects gives heterogeneous equality of their structural arrows. -/
private theorem comma_hom_heq {A B C : Type*} [Category A] [Category B] [Category C]
    {L : A ⥤ C} {P : B ⥤ C} {z w : Comma L P} (h : z = w) :
    HEq z.hom w.hom := by cases h; rfl

/-- Equality of actual relation points retains their entire structural map. -/
theorem point_hom_eq {Y : Scheme.{u}} {a b : Y ⟶ X}
    {α β : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x}
    (h : point a b α = point a b β) : α.hom = β.hom :=
  eq_of_heq (comma_hom_heq (congrArg (fun z : Fiber (Relation F x) Y => z.obj) h))

/-- Actual relation pullback keeps the original first scheme leg. -/
theorem relation_map_left {Y Z : Scheme.{u}} (g : Z ⟶ Y) (z : Fiber (Relation F x) Y) :
    (((Relation F x).map g.op.toLoc).toFunctor.obj z).obj.left.down.as =
      g ≫ z.obj.left.down.as := rfl

/-- With the composite legs written literally, restriction conjugates the mapped isomorphism by the pseudofunctor composition comparisons. -/
private theorem pullIso_rfl_eq {Y Z : Scheme.{u}} {a b : Y ⟶ X}
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Z ⟶ Y) :
    pullIso α g (g ≫ a) (g ≫ b) rfl rfl =
      (Cat.Hom.toNatIso (F.mapComp a.op.toLoc g.op.toLoc)).app x ≪≫
        (F.map g.op.toLoc).toFunctor.mapIso α ≪≫
          ((Cat.Hom.toNatIso (F.mapComp b.op.toLoc g.op.toLoc)).app x).symm := by
  unfold pullIso
  change (Cat.Hom.toNatIso (F.mapComp' a.op.toLoc g.op.toLoc
    (a.op.toLoc ≫ g.op.toLoc) rfl)).app x ≪≫
      (F.map g.op.toLoc).toFunctor.mapIso α ≪≫
        ((Cat.Hom.toNatIso (F.mapComp' b.op.toLoc g.op.toLoc
          (b.op.toLoc ≫ g.op.toLoc) rfl)).app x).symm = _
  rw [F.mapComp'_eq_mapComp a.op.toLoc g.op.toLoc,
    F.mapComp'_eq_mapComp b.op.toLoc g.op.toLoc]

/-- Pullback of an actual relation point is its actual pulled structural isomorphism. -/
theorem point_pullback {Y Z : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Z ⟶ Y) (ga gb : Z ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    ((Relation F x).map g.op.toLoc).toFunctor.obj (point a b α) =
      point ga gb (pullIso α g ga gb ha hb) := by
  subst ga
  subst gb
  rw [pullIso_rfl_eq]
  rfl

/-- Replacing the right leg by an equal map and transporting its arrow recovers the original relation object. -/
private theorem point_transport_right {Y : Scheme.{u}} (z : Fiber (Relation F x) Y)
    (b : Y ⟶ X) (hb : z.obj.right.down.as = b) :
    point z.obj.left.down.as b
      (arrowIso z ≪≫ eqToIso
        (congrArg (fun k : Y ⟶ X => (F.map k.op.toLoc).toFunctor.obj x) hb)) = z := by
  subst b
  simpa only [eqToIso_refl, Iso.trans_refl] using point_eta z

/-- The universal arrow is the original universal relation point, with
its target identified by the genuine over-modification. -/
theorem universal_point : point (source R) (target R) (universalIso R) = R.universal :=
  point_transport_right R.universal (target R) (universal_right R)

/-- The source of the classifying map is its original first scheme leg. -/
theorem classify_source {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x) :
    classify R a b α ≫ source R = a := by
  have h := congrArg (fun z : Fiber (Relation F x) Y => z.obj.left.down.as)
    (universal_pullback R (point a b α))
  exact (relation_map_left (classify R a b α) R.universal).symm.trans h

/-- The full original structural arrow is the pullback of the universal arrow. -/
theorem classify_arrow {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x) :
    pullHom (universalIso R).hom (classify R a b α) a b
      (classify_source R a b α) (classify_target R a b α) = α.hom := by
  have hp := point_pullback (source R) (target R) (universalIso R) (classify R a b α)
    a b (classify_source R a b α) (classify_target R a b α)
  rw [universal_point R] at hp
  have h := point_hom_eq (hp.symm.trans (universal_pullback R (point a b α)))
  rw [pullIso_hom] at h
  exact h

/-- All original relation points classify naturally under ordinary scheme maps. -/
theorem classify_pullback {Y Z : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Z ⟶ Y) (ga gb : Z ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    classify R ga gb (pullIso α g ga gb ha hb) = g ≫ classify R a b α := by
  exact (congrArg (fun z : Fiber (Relation F x) Z => R.classify z)
    (point_pullback a b α g ga gb ha hb)).symm.trans (R.classify_pullback g (point a b α))

/-- A scheme map is uniquely determined by both legs and its full universal-arrow value. -/
theorem classify_unique {Y : Scheme.{u}} (g : Y ⟶ R.total) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (ha : g ≫ source R = a) (hb : g ≫ target R = b)
    (hα : pullHom (universalIso R).hom g a b ha hb = α.hom) :
    g = classify R a b α := by
  have hp := point_pullback (source R) (target R) (universalIso R) g a b ha hb
  rw [universal_point R] at hp
  have hi : pullIso (universalIso R) g a b ha hb = α := Iso.ext hα
  rw [hi] at hp
  have h := congrArg (fun z : Fiber (Relation F x) Y => R.classify z) hp
  change R.classify (((Relation F x).map g.op.toLoc).toFunctor.obj R.universal) =
    R.classify (point a b α) at h
  rw [R.classify_pullback, R.classify_universal, Category.comp_id] at h
  exact h

/-- Pullback preserves the original identity structural isomorphism. -/
theorem pullIso_refl {Y Z : Scheme.{u}} (a : Y ⟶ X) (g : Z ⟶ Y)
    (ga : Z ⟶ X) (ha : g ≫ a = ga) :
    pullIso (Iso.refl ((F.map a.op.toLoc).toFunctor.obj x)) g ga ga ha ha = Iso.refl _ := by
  let A := (Cat.Hom.toNatIso (F.mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc
    (congrArg (fun k => k.op.toLoc) ha))).app x
  apply Iso.ext
  change A.hom ≫ (F.map g.op.toLoc).toFunctor.map (𝟙 _) ≫ A.inv = 𝟙 _
  rw [CategoryTheory.Functor.map_id]
  change A.hom ≫ (𝟙 ((F.map a.op.toLoc ≫ F.map g.op.toLoc).toFunctor.obj x)) ≫ A.inv = 𝟙 _
  rw [Category.id_comp]
  exact A.hom_inv_id

/-- Pullback preserves composition of original structural isomorphisms. -/
theorem pullIso_trans {Y Z : Scheme.{u}} {a b c : Y ⟶ X}
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (β : (F.map b.op.toLoc).toFunctor.obj x ≅ (F.map c.op.toLoc).toFunctor.obj x)
    (g : Z ⟶ Y) (ga gb gc : Z ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb)
    (hc : g ≫ c = gc) :
    pullIso (α ≪≫ β) g ga gc ha hc =
      pullIso α g ga gb ha hb ≪≫ pullIso β g gb gc hb hc := by
  unfold pullIso
  rw [CategoryTheory.Functor.mapIso_trans]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]

/-- Iterated pullback is the original pullback along the composite map. -/
theorem pullIso_pullIso {Y Z W : Scheme.{u}} {a b : Y ⟶ X}
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Z ⟶ Y) (ga gb : Z ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb)
    (h : W ⟶ Z) (ha' hb' : W ⟶ X) (hha : h ≫ ga = ha') (hhb : h ≫ gb = hb') :
    pullIso (pullIso α g ga gb ha hb) h ha' hb' hha hhb =
      pullIso α (h ≫ g) ha' hb' (by rw [Category.assoc, ha, hha])
        (by rw [Category.assoc, hb, hhb]) := by
  apply Iso.ext
  simp only [pullIso_hom]
  exact pullHom_pullHom α.hom g ga gb h ha' hb' ha hb hha hhb

/-- The actual unit is classified by the original identity structural arrow. -/
def unit : X ⟶ R.total :=
  classify R (𝟙 X) (𝟙 X) (Iso.refl ((F.map (𝟙 X).op.toLoc).toFunctor.obj x))

/-- The unit retains the original atlas source. -/
theorem unit_source : unit R ≫ source R = 𝟙 X :=
  classify_source R _ _ _

/-- The unit retains the native atlas target. -/
theorem unit_target : unit R ≫ target R = 𝟙 X :=
  classify_target R _ _ _

/-- The unit pulls back to the identity relation on every original test. -/
theorem classify_identity {Y : Scheme.{u}} (a : Y ⟶ X) :
    classify R a a (Iso.refl ((F.map a.op.toLoc).toFunctor.obj x)) = a ≫ unit R := by
  have h := classify_pullback R (𝟙 X) (𝟙 X)
    (Iso.refl ((F.map (𝟙 X).op.toLoc).toFunctor.obj x)) a a a
    (Category.comp_id a) (Category.comp_id a)
  rw [pullIso_refl] at h
  exact h

/-- The actual composable-pair scheme; the first arrow is followed by the second. -/
def Composable : Scheme.{u} := pullback (target R) (source R)

/-- The first universal arrow on the actual composable-pair scheme. -/
def firstIso :
    (F.map (pullback.fst (target R) (source R) ≫ source R).op.toLoc).toFunctor.obj x ≅
      (F.map (pullback.fst (target R) (source R) ≫ target R).op.toLoc).toFunctor.obj x :=
  pullIso (universalIso R) (pullback.fst (target R) (source R)) _ _ rfl rfl

/-- The second universal arrow uses the native equality defining the pullback. -/
def secondIso :
    (F.map (pullback.fst (target R) (source R) ≫ target R).op.toLoc).toFunctor.obj x ≅
      (F.map (pullback.snd (target R) (source R) ≫ target R).op.toLoc).toFunctor.obj x :=
  pullIso (universalIso R) (pullback.snd (target R) (source R)) _ _
    pullback.condition.symm rfl

/-- Composition is the actual classifying map of the two original universal arrows. -/
def composition : Composable R ⟶ R.total :=
  classify R _ _ (firstIso R ≪≫ secondIso R)

/-- Composition retains the first original source map. -/
theorem composition_source : composition R ≫ source R =
    pullback.fst (target R) (source R) ≫ source R :=
  classify_source R _ _ _

/-- Composition retains the second native target map. -/
theorem composition_target : composition R ≫ target R =
    pullback.snd (target R) (source R) ≫ target R :=
  classify_target R _ _ _

/-- The original universal arrow itself is classified by the identity scheme map. -/
theorem classify_universal_arrow :
    classify R (source R) (target R) (universalIso R) = 𝟙 R.total := by
  change R.classify (point (source R) (target R) (universalIso R)) = _
  rw [universal_point R, R.classify_universal]

/-- Inversion is the actual classifier of the inverse original universal arrow. -/
def inverse : R.total ⟶ R.total :=
  classify R (target R) (source R) (universalIso R).symm

/-- Inversion exchanges the original source and native target. -/
theorem inverse_source : inverse R ≫ source R = target R :=
  classify_source R _ _ _

/-- Inversion exchanges the native target and original source. -/
theorem inverse_target : inverse R ≫ target R = source R :=
  classify_target R _ _ _

/-- Pullback preserves inversion of original structural isomorphisms. -/
theorem pullIso_symm {Y Z : Scheme.{u}} {a b : Y ⟶ X}
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Z ⟶ Y) (ga gb : Z ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    pullIso α.symm g gb ga hb ha = (pullIso α g ga gb ha hb).symm := by
  simp only [pullIso, CategoryTheory.Functor.mapIso_symm, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc]

/-- Two actual inversions recover the original scheme map, by full point classification. -/
theorem inverse_involutive : inverse R ≫ inverse R = 𝟙 R.total := by
  have hi : pullIso (universalIso R) (inverse R) (target R) (source R)
      (inverse_source R) (inverse_target R) = (universalIso R).symm :=
    Iso.ext (classify_arrow R (target R) (source R) (universalIso R).symm)
  have h := classify_pullback R (target R) (source R) (universalIso R).symm
    (inverse R) (source R) (target R) (inverse_target R) (inverse_source R)
  rw [pullIso_symm, hi, Iso.symm_symm_eq, classify_universal_arrow R] at h
  exact h.symm

/-- The original inversion is a native scheme isomorphism. -/
def inversionIso : R.total ≅ R.total where
  hom := inverse R
  inv := inverse R
  hom_inv_id := inverse_involutive R
  inv_hom_id := inverse_involutive R

/-- The target inherits flatness from the actual represented projection. -/
theorem target_flat [Flat R.projection] : Flat (target R) := by
  change Flat R.projection
  infer_instance

/-- The original source is flat whenever the actual atlas-fiber projection
is flat, because inversion is a native isomorphism exchanging the legs. -/
theorem source_flat [Flat R.projection] : Flat (source R) := by
  haveI : IsIso (inverse R) := by
    change IsIso (inversionIso R).hom
    infer_instance
  haveI : Flat (target R) := target_flat R
  rw [← inverse_target R]
  infer_instance

/-- Every original composable pair has its native map into the actual pullback. -/
def pair {Y : Scheme.{u}} (g h : Y ⟶ R.total) (w : g ≫ target R = h ≫ source R) :
    Y ⟶ Composable R := pullback.lift g h w

/-- The native pullback recovers the first original arrow of the pair. -/
theorem pair_fst {Y : Scheme.{u}} (g h : Y ⟶ R.total)
    (w : g ≫ target R = h ≫ source R) :
    pair R g h w ≫ pullback.fst (target R) (source R) = g :=
  pullback.lift_fst _ _ _

/-- The native pullback recovers the second original arrow of the pair. -/
theorem pair_snd {Y : Scheme.{u}} (g h : Y ⟶ R.total)
    (w : g ≫ target R = h ≫ source R) :
    pair R g h w ≫ pullback.snd (target R) (source R) = h :=
  pullback.lift_snd _ _ _

/-- Pullback respects equality of the original scheme map, including
its ordinary source/target identifications. -/
theorem pullIso_congr {Y Z : Scheme.{u}} {a b : Y ⟶ X}
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    {g g' : Z ⟶ Y} (h : g = g') (ga gb : Z ⟶ X)
    (ha : g ≫ a = ga) (hb : g ≫ b = gb)
    (ha' : g' ≫ a = ga) (hb' : g' ≫ b = gb) :
    pullIso α g ga gb ha hb = pullIso α g' ga gb ha' hb' := by
  subst g'
  rfl

/-- The first universal structural arrow evaluates to the original first pair member. -/
theorem firstIso_pair {Y : Scheme.{u}} (g h : Y ⟶ R.total)
    (w : g ≫ target R = h ≫ source R) (a b : Y ⟶ X)
    (ha : g ≫ source R = a) (hb : g ≫ target R = b) :
    pullIso (firstIso R) (pair R g h w) a b
      (by rw [← Category.assoc, pair_fst, ha])
      (by rw [← Category.assoc, pair_fst, hb]) =
    pullIso (universalIso R) g a b ha hb := by
  unfold firstIso
  rw [pullIso_pullIso]
  exact pullIso_congr (universalIso R) (pair_fst R g h w) a b _ _ ha hb

/-- The second universal structural arrow evaluates to the original second pair member. -/
theorem secondIso_pair {Y : Scheme.{u}} (g h : Y ⟶ R.total)
    (w : g ≫ target R = h ≫ source R) (a b : Y ⟶ X)
    (ha : h ≫ source R = a) (hb : h ≫ target R = b) :
    pullIso (secondIso R) (pair R g h w) a b
      (by rw [← Category.assoc, pair_fst, w, ha])
      (by rw [← Category.assoc, pair_snd, hb]) =
    pullIso (universalIso R) h a b ha hb := by
  unfold secondIso
  rw [pullIso_pullIso]
  exact pullIso_congr (universalIso R) (pair_snd R g h w) a b _ _ ha hb

/-- Composition on the actual groupoid scheme classifies composition of the
original structural isomorphisms on every ordinary test. -/
theorem composition_pair {Y : Scheme.{u}} (g h : Y ⟶ R.total)
    (w : g ≫ target R = h ≫ source R) (a b c : Y ⟶ X)
    (ha : g ≫ source R = a) (hb : g ≫ target R = b)
    (hb' : h ≫ source R = b) (hc : h ≫ target R = c) :
    pair R g h w ≫ composition R = classify R a c
      (pullIso (universalIso R) g a b ha hb ≪≫
        pullIso (universalIso R) h b c hb' hc) := by
  have h := classify_pullback R
    (pullback.fst (target R) (source R) ≫ source R)
    (pullback.snd (target R) (source R) ≫ target R)
    (firstIso R ≪≫ secondIso R) (pair R g h w) a c
    (by rw [← Category.assoc, pair_fst, ha])
    (by rw [← Category.assoc, pair_snd, hc])
  rw [pullIso_trans _ _ _ a b c _ (by rw [← Category.assoc, pair_fst, hb]) _,
    firstIso_pair R, secondIso_pair R] at h
  exact h.symm

/-- The classifying map of a composite is the native composite of its
classifying pair, with no hand-supplied composition map. -/
theorem classify_comp {Y : Scheme.{u}} (a b c : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (β : (F.map b.op.toLoc).toFunctor.obj x ≅ (F.map c.op.toLoc).toFunctor.obj x) :
    classify R a c (α ≪≫ β) =
      pair R (classify R a b α) (classify R b c β)
        ((classify_target R a b α).trans (classify_source R b c β).symm) ≫ composition R := by
  have h := composition_pair R (classify R a b α) (classify R b c β)
    ((classify_target R a b α).trans (classify_source R b c β).symm) a b c
    (classify_source R a b α) (classify_target R a b α)
    (classify_source R b c β) (classify_target R b c β)
  have hα : pullIso (universalIso R) (classify R a b α) a b
    (classify_source R a b α) (classify_target R a b α) = α :=
    Iso.ext (classify_arrow R a b α)
  have hβ : pullIso (universalIso R) (classify R b c β) b c
    (classify_source R b c β) (classify_target R b c β) = β :=
    Iso.ext (classify_arrow R b c β)
  rw [hα, hβ] at h
  exact h.symm

/-- The actual unit classifies the original identity structural arrow. -/
theorem unit_arrow :
    pullHom (universalIso R).hom (unit R) (𝟙 X) (𝟙 X)
      (unit_source R) (unit_target R) =
    𝟙 ((F.map (𝟙 X).op.toLoc).toFunctor.obj x) :=
  classify_arrow R _ _ (Iso.refl _)

/-- The actual composition classifies composition of its two original structural arrows. -/
theorem composition_arrow :
    pullHom (universalIso R).hom (composition R)
      (pullback.fst (target R) (source R) ≫ source R)
      (pullback.snd (target R) (source R) ≫ target R)
      (composition_source R) (composition_target R) =
    (firstIso R).hom ≫ (secondIso R).hom :=
  classify_arrow R _ _ (firstIso R ≪≫ secondIso R)

/-- The native inversion classifies the inverse original structural arrow. -/
theorem inverse_arrow :
    pullHom (universalIso R).hom (inverse R) (target R) (source R)
      (inverse_source R) (inverse_target R) = (universalIso R).inv :=
  classify_arrow R _ _ (universalIso R).symm

end AtlasGroupoid
end SHIGURE.StackGeometry

