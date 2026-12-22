import Formal.SHIGURE.Part7.LocalReconstruction.RelativeChanges
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleComparisons

/-! # Independent candidates with parameter and witness comparisons (§22.3)

The two tables are on raw objects and raw arrows. In particular they can
test a state square together with the chosen correspondence of parameters
and witnesses. The comparison table need only be closed on admitted
objects. No choice of a generating expression is used in either table.

## Implementation notes

Setting 22.4 permits different comparison tests between the same admitted objects. The
subtype of raw arrows satisfying the table is closed by the three given laws. Forming
a full subcategory instead could restore a forbidden witness correspondence.
-/

noncomputable section

universe u v w z r s t h

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory ConstrainedChanges SemanticChanges

/-- Independent conditions on raw records and raw comparisons in Setting 22.4. -/
structure Criteria (X : Type u) [Category.{v} X] [IsGroupoid X] where
  /-- The predicate on all raw candidates. -/
  objects : Tables (fun _ : X => Prop)
  /-- The comparison test on all raw arrows at the specified endpoints. -/
  arrows : ∀ x y : X, Tables (fun _ : x ⟶ y => Prop)
  refl : ∀ {x}, objects.value x → (arrows x x).value (𝟙 x)
  trans : ∀ {x y z}, objects.value x → objects.value y → objects.value z →
    ∀ (f : x ⟶ y) (g : y ⟶ z), (arrows x y).value f → (arrows y z).value g →
      (arrows x z).value (f ≫ g)
  symm : ∀ {x y}, objects.value x → objects.value y →
    ∀ f : x ⟶ y, (arrows x y).value f → (arrows y x).value (inv f)

namespace Criteria

variable {X : Type u} [Category.{v} X] [IsGroupoid X]
  {Y : Type w} [Category.{z} Y] [IsGroupoid Y] (t : Criteria X)

/-- A record includes the primitive parameters and witnesses in its raw data. -/
structure Record where
  data : X
  admitted : t.objects.value data

/-- Restriction of the raw composition and inverse is justified by the prescribed comparison
tests. -/
instance : Groupoid t.Record where
  Hom x y := {f : x.data ⟶ y.data // (t.arrows x.data y.data).value f}
  id x := ⟨𝟙 _,t.refl x.admitted⟩
  comp {x y z} f g := ⟨f.val ≫ g.val,t.trans x.admitted y.admitted z.admitted
    _ _ f.property g.property⟩
  inv {x y} f := ⟨inv f.val,t.symm x.admitted y.admitted _ f.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)
  inv_comp f := Subtype.ext (IsIso.inv_hom_id f.val)
  comp_inv f := Subtype.ext (IsIso.hom_inv_id f.val)

/-- Primitive comparisons are retained as arrows of the original raw category. -/
def underlying : t.Record ⥤ X where
  obj x := x.data
  map f := f.val

variable (N : X ≌ Y)

/-- Form both tables locally by the primitive assembly, prior to testing
any fixed identification or allowed evaluation. -/
def read : Criteria Y where
  objects := Tables.read (fun y => t.objects.value (N.inverse.obj y))
  arrows x y := Tables.read (fun f => (t.arrows _ _).value (N.inverse.map f))
  refl {x} hx := by
    change (t.arrows _ _).value (N.inverse.map (𝟙 x))
    rw [N.inverse.map_id]
    exact t.refl hx
  trans hx hy hz f g hf hg := by
    change (t.arrows _ _).value (N.inverse.map (f ≫ g))
    rw [N.inverse.map_comp]
    exact t.trans hx hy hz _ _ hf hg
  symm hx hy f hf := by
    change (t.arrows _ _).value (N.inverse.map (inv f))
    rw [CategoryTheory.Functor.map_inv]
    exact t.symm hx hy _ hf

/-- A local record assembles to an actual record carrying the same evidence. -/
def assembly : (t.read N).Record ⥤ t.Record where
  obj y := ⟨N.inverse.obj y.data,y.admitted⟩
  map f := ⟨N.inverse.map f.val,f.property⟩
  map_id _ := Subtype.ext (N.inverse.map_id _)
  map_comp _ _ := Subtype.ext (N.inverse.map_comp _ _)

/-- All raw comparisons satisfying the specified condition lift uniquely. -/
def fullyFaithful : (t.assembly N).FullyFaithful where
  preimage {x y} f := ⟨N.inverse.preimage f.val,by
    change (t.arrows _ _).value (N.inverse.map (N.inverse.preimage f.val))
    rw [N.inverse.map_preimage]
    exact f.property⟩
  map_preimage f := Subtype.ext (N.inverse.map_preimage f.val)
  preimage_map f := Subtype.ext (N.inverse.preimage_map f.val)

/-- The only issue with multiple names is transport of the primitive
tests under the specified change of name. For strict table readings these
two tests follow from the identity test. -/
def Renaming : Prop := ∀ x : X, t.objects.value x →
  t.objects.value (N.inverse.obj (N.functor.obj x)) ∧
    (t.arrows _ _).value (N.unitIso.hom.app x)

variable (h : t.Renaming N)

include h in
/-- The unit comparison and its inverse transport admissibility of a raw arrow in both
directions. -/
theorem comparison_iff (x y : t.Record) (f : x.data ⟶ y.data) :
    ((t.read N).arrows _ _).value (N.functor.map f) ↔ (t.arrows _ _).value f := by
  obtain ⟨hx,ux⟩ := h _ x.admitted
  obtain ⟨hy,uy⟩ := h _ y.admitted
  change (t.arrows _ _).value (N.inverse.map (N.functor.map f)) ↔ _
  constructor
  · intro hf
    have H := t.trans x.admitted hy y.admitted _ _
      (t.trans x.admitted hx hy _ _ ux hf) (t.symm y.admitted hy _ uy)
    have eq : N.unitIso.hom.app x.data ≫ N.inverse.map (N.functor.map f) =
        f ≫ N.unitIso.hom.app y.data := N.unit_naturality f
    rw [eq,Category.assoc,IsIso.hom_inv_id,Category.comp_id] at H
    exact H
  · intro hf
    rw [N.inv_fun_map]
    have H := t.symm x.admitted hx _ ux
    rw [IsIso.inv_eq_of_hom_inv_id (N.unitIso.hom_inv_id_app x.data)] at H
    exact t.trans hx x.admitted hy _ _ H (t.trans x.admitted y.admitted hy _ _ hf uy)

/-- All components are read by the specified raw functor. -/
def reading : t.Record ⥤ (t.read N).Record where
  obj x := ⟨N.functor.obj x.data,(h x.data x.admitted).1⟩
  map {x y} f := ⟨N.functor.map f.val,(t.comparison_iff N h x y f.val).mpr f.property⟩
  map_id _ := Subtype.ext (N.functor.map_id _)
  map_comp _ _ := Subtype.ext (N.functor.map_comp _ _)

/-- The displayed change of names is a comparison of admitted records. -/
def unit : 𝟭 t.Record ≅ t.reading N h ⋙ t.assembly N :=
  NatIso.ofComponents (fun x => asIso
    (⟨N.unitIso.hom.app x.data,(h _ x.admitted).2⟩ :
      x ⟶ (t.assembly N).obj ((t.reading N h).obj x))) (by
        intro x y f
        exact Subtype.ext (N.unitIso.hom.naturality f.val))

/-- The raw comparison, restricted to the two independently tested tables,
is a comparison of every record and every one of its automorphisms. -/
theorem isEquivalence : (t.reading N h).IsEquivalence := by
  letI : (t.assembly N).IsEquivalence := {
    full := (t.fullyFaithful N).full
    faithful := (t.fullyFaithful N).faithful
    essSurj := ⟨fun x => ⟨(t.reading N h).obj x,⟨(t.unit N h).symm.app x⟩⟩⟩ }
  letI := CategoryTheory.Functor.isEquivalence_of_iso (t.unit N h)
  exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (t.assembly N)

/-- When the round trip is an equality, reflexivity provides the required comparison of the
two names. -/
private theorem identity_test {x y : X} (hx : t.objects.value x) (q : x = y) :
    t.objects.value y ∧ (t.arrows _ _).value (eqToHom q) := by
  subst y
  exact ⟨hx,t.refl hx⟩

/-- With actual category isomorphisms no renaming condition is required. -/
theorem strict {Z : Type u} [Category.{v} Z] [IsGroupoid Z] (i : Cat.of X ≅ Cat.of Z) :
    t.Renaming (Cat.equivOfIso i) := by
  intro x hx
  have eq : 𝟭 X = i.hom.toFunctor ⋙ i.inv.toFunctor :=
    congrArg (fun f => f.toFunctor) i.hom_inv_id.symm
  change t.objects.value _ ∧ (t.arrows _ _).value ((eqToIso eq).hom.app x)
  rw [eqToIso.hom,eqToHom_app]
  exact t.identity_test hx _

/-- Admissibility is evaluated on the complete assembled primitive input. -/
theorem object_iff (y : Y) :
    (t.read N).objects.value y ↔ t.objects.value (N.inverse.obj y) := Iff.rfl

/-- At a strict presentation the object round trip alone gives preservation
and reflection of *all* the independent tests, including rejections. -/
theorem strict_iff {Z : Type u} [Category.{v} Z] [IsGroupoid Z]
    (i : Cat.of X ≅ Cat.of Z) (x : X) :
    t.objects.value x ↔ (t.read (Y := Z) (Cat.equivOfIso i)).objects.value (i.hom.toFunctor.obj x) := by
  have eq : i.hom.toFunctor ⋙ i.inv.toFunctor = 𝟭 X :=
    congrArg (fun f => f.toFunctor) i.hom_inv_id
  change t.objects.value x ↔ t.objects.value ((i.hom.toFunctor ⋙ i.inv.toFunctor).obj x)
  rw [eq]
  rfl

end Criteria

/-- The raw input category retains every change and the chosen independent
parameter and witness correspondences. -/
def witnessed {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
    {W : Type r} [Groupoid.{s} W] {W' : Type t} [Groupoid.{h} W']
    (N : C ≌ D) (B : W ≌ W') :
    ChangeGroupoid C × W ≌ ChangeGroupoid D × W' :=
  (Changes.all N).prod B

end SHIGURE.Reconstruction.Relative
