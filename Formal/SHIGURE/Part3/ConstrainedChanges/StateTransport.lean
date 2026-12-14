import Formal.SHIGURE.Part3.SemanticChanges.OperationWordTranslation
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! # State transport (Chapter 8, §8.5)

## Implementation notes

A transport is an arbitrary missing edge of a commuting triangle in the category
of state maps. It is deliberately not a homomorphism of operation systems.
The categorical construction applies in particular to sets and to functor
categories; the latter is essential because Proposition 8.18 quantifies over
all algebras over the current coefficient algebra, rather than its points alone.
-/

universe u v w b bh b' bh' s

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

/-- Construction 8.17: the full fiber of postcomposition by `h` at `i`. -/
def Transport {D X₀ X₁ : C} (h : X₁ ⟶ X₀) (i : D ⟶ X₀) :=
  {m : D ⟶ X₁ // m ≫ h = i}

/-- The underlying state map; this API imposes no operation preservation. -/
def Transport.map {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    (m : Transport h i) : D ⟶ X₁ := m.val

/-- Equation (8.3), in composition order used by mathlib. -/
theorem Transport.comm {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    (m : Transport h i) : m.map ≫ h = i := m.property

/-- Extensionality API for the missing edge of a transport triangle. -/
@[ext] theorem Transport.ext {D X₀ X₁ : C} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    {m n : Transport h i} (he : m.map = n.map) : m = n := Subtype.ext he

/-- Construction 8.17 is exactly the set-theoretic fiber, without quotienting maps. -/
def transportFiberEquiv {D X₀ X₁ : C} (h : X₁ ⟶ X₀) (i : D ⟶ X₀) :
    Transport h i ≃ ↥((fun m : D ⟶ X₁ => m ≫ h) ⁻¹' {i}) := Equiv.refl _

/-- Connection to the ordinary category of commuting triangles in mathlib. -/
def transportOverHomEquiv {D X₀ X₁ : C} (h : X₁ ⟶ X₀) (i : D ⟶ X₀) :
    Transport h i ≃ (Over.mk i ⟶ Over.mk h) where
  toFun m := Over.homMk m.map m.comm
  invFun f := ⟨f.left, Over.w f⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl

/-- Theorem 8.16: composition with an explicitly supplied intermediate lift.
`j` represents the inclusion of the intermediate transport domain. -/
def Transport.comp {D₀ D₁ X₀ X₁ X₂ : C}
    {h₀₁ : X₁ ⟶ X₀} {h₁₂ : X₂ ⟶ X₁} {i₀ : D₀ ⟶ X₀} {i₁ : D₁ ⟶ X₁}
    (m₀₁ : Transport h₀₁ i₀) (m₁₂ : Transport h₁₂ i₁)
    (j : D₀ ⟶ D₁) (hj : j ≫ i₁ = m₀₁.map) : Transport (h₁₂ ≫ h₀₁) i₀ :=
  ⟨j ≫ m₁₂.map, by rw [Category.assoc, ← Category.assoc m₁₂.map, m₁₂.comm,
    ← Category.assoc, hj, m₀₁.comm]⟩

/-- Ambient category of arbitrary commuting triangles. State-subset transports
are selected below by `TransportTriangle.IsSubobject`. -/
@[ext] structure TransportTriangle (C : Type u) [Category.{v} C] where
  /-- Transport domain. -/
  domain : C
  /-- Old states. -/
  old : C
  /-- New states. -/
  new : C
  /-- Domain inclusion (monic in the state-subset application). -/
  inclusion : domain ⟶ old
  /-- Semantic map on underlying states. -/
  semantic : new ⟶ old
  /-- The missing edge and its triangle equation. -/
  transport : Transport semantic inclusion

/-- Natural comparison of triangles; all three commutative squares are retained. -/
@[ext] structure TransportTriangleHom (x y : TransportTriangle C) where
  /-- Map of transport domains. -/
  domain : x.domain ⟶ y.domain
  /-- Map of old states. -/
  old : x.old ⟶ y.old
  /-- Map of new states. -/
  new : x.new ⟶ y.new
  /-- Compatibility of semantic maps. -/
  semantic_comm : new ≫ y.semantic = x.semantic ≫ old
  /-- Compatibility of domain inclusions. -/
  inclusion_comm : domain ≫ y.inclusion = x.inclusion ≫ old
  /-- Compatibility of transports. -/
  transport_comm : domain ≫ y.transport.map = x.transport.map ≫ new

/-- The ordinary diagram category; its core retains exactly invertible comparisons. -/
instance transportTriangleCategory : Category (TransportTriangle C) where
  Hom := TransportTriangleHom
  id x := ⟨𝟙 _, 𝟙 _, 𝟙 _, by simp, by simp, by simp⟩
  comp f g :=
    ⟨f.domain ≫ g.domain, f.old ≫ g.old, f.new ≫ g.new,
      by rw [Category.assoc, g.semantic_comm, ← Category.assoc, f.semantic_comm, Category.assoc],
      by rw [Category.assoc, g.inclusion_comm, ← Category.assoc, f.inclusion_comm, Category.assoc],
      by rw [Category.assoc, g.transport_comm, ← Category.assoc, f.transport_comm, Category.assoc]⟩
  id_comp := by intros; ext <;> simp
  comp_id := by intros; ext <;> simp
  assoc := by intros; ext <;> simp [Category.assoc]

/-- Ambient groupoid of arbitrary triangles. The main state-subset groupoid
is `StateTransportGroupoid`; this helper also allows nonmonic base maps. -/
abbrev TransportGroupoid (C : Type u) [Category.{v} C] := Core (TransportTriangle C)

/-- Inverting the two vertical isomorphisms reverses a comparison square. -/
private theorem reverseSquare {A A' B B' : C} (a : A ≅ A') (b : B ≅ B')
    (f : A ⟶ B) (g : A' ⟶ B') (h : a.hom ≫ g = f ≫ b.hom) :
    a.inv ≫ f = g ≫ b.inv := by
  apply (cancel_epi a.hom).mp
  rw [← Category.assoc a.hom a.inv, Iso.hom_inv_id, Category.id_comp,
    ← Category.assoc a.hom g, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Assemble the three invertible vertex maps of a commuting triangle. -/
private def triangleIsoMk {x y : TransportTriangle C}
    (b : x.domain ≅ y.domain) (a₀ : x.old ≅ y.old) (a₁ : x.new ≅ y.new)
    (hs : a₁.hom ≫ y.semantic = x.semantic ≫ a₀.hom)
    (hi : b.hom ≫ y.inclusion = x.inclusion ≫ a₀.hom)
    (ht : b.hom ≫ y.transport.map = x.transport.map ≫ a₁.hom) : x ≅ y where
  hom := ⟨b.hom, a₀.hom, a₁.hom, hs, hi, ht⟩
  inv := ⟨b.inv, a₀.inv, a₁.inv, reverseSquare a₁ a₀ _ _ hs,
    reverseSquare b a₀ _ _ hi, reverseSquare b a₁ _ _ ht⟩
  hom_inv_id := TransportTriangleHom.ext b.hom_inv_id a₀.hom_inv_id a₁.hom_inv_id
  inv_hom_id := TransportTriangleHom.ext b.inv_hom_id a₀.inv_hom_id a₁.inv_hom_id

/-- A comparison is precisely the three isomorphisms and the three equations
of Construction 8.17, rather than an identification of their isomorphism classes. -/
theorem transport_comparison_iso_iff (x y : TransportTriangle C) :
    Nonempty (x ≅ y) ↔ ∃ (b : x.domain ≅ y.domain) (a₀ : x.old ≅ y.old)
      (a₁ : x.new ≅ y.new),
      a₁.hom ≫ y.semantic = x.semantic ≫ a₀.hom ∧
      b.hom ≫ y.inclusion = x.inclusion ≫ a₀.hom ∧
      b.hom ≫ y.transport.map = x.transport.map ≫ a₁.hom := by
  constructor
  · rintro ⟨e⟩
    let b : x.domain ≅ y.domain := ⟨e.hom.domain, e.inv.domain,
      congrArg (fun f : x ⟶ x => f.domain) e.hom_inv_id,
      congrArg (fun f : y ⟶ y => f.domain) e.inv_hom_id⟩
    let a₀ : x.old ≅ y.old := ⟨e.hom.old, e.inv.old,
      congrArg (fun f : x ⟶ x => f.old) e.hom_inv_id,
      congrArg (fun f : y ⟶ y => f.old) e.inv_hom_id⟩
    let a₁ : x.new ≅ y.new := ⟨e.hom.new, e.inv.new,
      congrArg (fun f : x ⟶ x => f.new) e.hom_inv_id,
      congrArg (fun f : y ⟶ y => f.new) e.inv_hom_id⟩
    exact ⟨b, a₀, a₁, e.hom.semantic_comm, e.hom.inclusion_comm, e.hom.transport_comm⟩
  · rintro ⟨b, a₀, a₁, hs, hi, ht⟩
    exact ⟨triangleIsoMk b a₀ a₁ hs hi ht⟩

/-- Proposition 8.18: any state-map functor acts on all triangle data. -/
@[simps] def TransportTriangle.map {C' : Type w} [Category C'] (F : C ⥤ C') :
    TransportTriangle C ⥤ TransportTriangle C' where
  obj x :=
    { domain := F.obj x.domain
      old := F.obj x.old
      new := F.obj x.new
      inclusion := F.map x.inclusion
      semantic := F.map x.semantic
      transport := ⟨F.map x.transport.map, by rw [← F.map_comp, x.transport.comm]⟩ }
  map {x y} f :=
    { domain := F.map f.domain
      old := F.map f.old
      new := F.map f.new
      semantic_comm := by
        change F.map f.new ≫ F.map y.semantic = F.map x.semantic ≫ F.map f.old
        rw [← F.map_comp, f.semantic_comm, F.map_comp]
      inclusion_comm := by
        change F.map f.domain ≫ F.map y.inclusion = F.map x.inclusion ≫ F.map f.old
        rw [← F.map_comp, f.inclusion_comm, F.map_comp]
      transport_comm := by
        change F.map f.domain ≫ F.map y.transport.map = F.map x.transport.map ≫ F.map f.new
        rw [← F.map_comp, f.transport_comm, F.map_comp] }
  map_id x := by
    apply TransportTriangleHom.ext
    · change F.map (𝟙 x.domain) = 𝟙 (F.obj x.domain)
      exact F.map_id _
    · change F.map (𝟙 x.old) = 𝟙 (F.obj x.old)
      exact F.map_id _
    · change F.map (𝟙 x.new) = 𝟙 (F.obj x.new)
      exact F.map_id _
  map_comp f g := by
    apply TransportTriangleHom.ext
    · change F.map (f.domain ≫ g.domain) = F.map f.domain ≫ F.map g.domain
      exact F.map_comp _ _
    · change F.map (f.old ≫ g.old) = F.map f.old ≫ F.map g.old
      exact F.map_comp _ _
    · change F.map (f.new ≫ g.new) = F.map f.new ≫ F.map g.new
      exact F.map_comp _ _

/-- Apply a natural isomorphism to all three vertices of the original triangle. -/
private def triangleMapIso {C' : Type w} [Category C'] {F G : C ⥤ C'}
    (α : F ≅ G) : TransportTriangle.map F ≅ TransportTriangle.map G :=
  NatIso.ofComponents (fun x => triangleIsoMk (α.app x.domain) (α.app x.old) (α.app x.new)
    (α.hom.naturality x.semantic).symm (α.hom.naturality x.inclusion).symm
    (α.hom.naturality x.transport.map).symm) (by
      intro x y f
      apply TransportTriangleHom.ext
      · exact α.hom.naturality f.domain
      · exact α.hom.naturality f.old
      · exact α.hom.naturality f.new)

/-- Ambient triangle equivalence helper. For the state-subset family and the
actual three-component action use `stateTransportPresentationEquivalence`. -/
theorem transport_presentation_equivalence {C' : Type w} [Category C'] (e : C ≌ C') :
    Nonempty (TransportGroupoid C ≌ TransportGroupoid C') := by
  let E : TransportTriangle C ≌ TransportTriangle C' :=
    { functor := TransportTriangle.map e.functor
      inverse := TransportTriangle.map e.inverse
      unitIso := triangleMapIso e.unitIso
      counitIso := triangleMapIso e.counitIso
      functor_unitIso_comp x := by
        apply TransportTriangleHom.ext
        · exact e.functor_unitIso_comp x.domain
        · exact e.functor_unitIso_comp x.old
        · exact e.functor_unitIso_comp x.new }
  exact ⟨E.core⟩

/-- Transport restriction along a change of indexing category. -/
def Transport.precompose {B : Type u} {B' : Type w} [Category B] [Category B']
    {X₀ X₁ D : B ⥤ Type v} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    (m : Transport h i) (F : B' ⥤ B) :
    Transport (whiskerLeft F h) (whiskerLeft F i) :=
  ⟨whiskerLeft F m.map, by
    change whiskerLeft F (m.map ≫ h) = _
    rw [m.comm]⟩

/-- Proposition 8.18: restriction preserves the actual composite state map. -/
theorem transport_precompose_map {B : Type u} {B' : Type w} [Category B] [Category B']
    {X₀ X₁ D : B ⥤ Type v} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    (m : Transport h i) (F : B' ⥤ B) :
    (m.precompose F).map = whiskerLeft F m.map := rfl

/-- Fixed-arrow natural transfer fiber over every algebra above S. When i
is a subfunctor, `algebraTransportToMain` embeds it into the main monic-domain
family. The ambient fiber helper also permits general nonmonic maps. -/
abbrev AlgebraTransport {k : Type u} [CommRing k] (S : CommAlgCat.{u} k)
    (X₀ X₁ D : CommAlgCat.{u} k ⥤ Type u) (h : X₁ ⟶ X₀) (i : D ⟶ X₀) :=
  Transport (whiskerLeft (Under.forget S) h) (whiskerLeft (Under.forget S) i)

/-- Successive reindexings of a transport agree with precomposition by the
composite indexing functor, including on the transport map. For declaration
restriction by a word translation, see `PartialSystemFamily.restrict_precompose`
in NaturalStateTransport. -/
theorem transport_restriction_commutes {B₀ B₁ B₂ : Type u}
    [Category B₀] [Category B₁] [Category B₂]
    {X₀ X₁ D : B₀ ⥤ Type v} {h : X₁ ⟶ X₀} {i : D ⟶ X₀}
    (m : Transport h i) (F : B₁ ⥤ B₀) (G : B₂ ⥤ B₁) :
    (m.precompose F).precompose G = m.precompose (G ⋙ F) := by
  rfl

/-- Construction 8.17: conjugating the missing edge by the three fixed-data
isomorphisms preserves precisely the triangle equation. -/
theorem transport_conjugate_comm {D D' X₀ X₀' X₁ X₁' : C}
    {h : X₁ ⟶ X₀} {i : D ⟶ X₀} {h' : X₁' ⟶ X₀'} {i' : D' ⟶ X₀'}
    (m : Transport h i) (b : D ≅ D') (a₀ : X₀ ≅ X₀') (a₁ : X₁ ≅ X₁')
    (hh : a₁.hom ≫ h' = h ≫ a₀.hom) (hi : b.hom ≫ i' = i ≫ a₀.hom) :
    (b.inv ≫ m.map ≫ a₁.hom) ≫ h' = i' := by
  simp only [Category.assoc, hh]
  rw [← Category.assoc m.map h, m.comm, ← hi, Iso.inv_hom_id_assoc]

/-- All transfers are transported by the explicit formula `a₁ m b⁻¹`. -/
def Transport.conjugate {D D' X₀ X₀' X₁ X₁' : C}
    {h : X₁ ⟶ X₀} {i : D ⟶ X₀} {h' : X₁' ⟶ X₀'} {i' : D' ⟶ X₀'}
    (m : Transport h i) (b : D ≅ D') (a₀ : X₀ ≅ X₀') (a₁ : X₁ ≅ X₁')
    (hh : a₁.hom ≫ h' = h ≫ a₀.hom) (hi : b.hom ≫ i' = i ≫ a₀.hom) :
    Transport h' i' :=
  ⟨b.inv ≫ m.map ≫ a₁.hom, transport_conjugate_comm m b a₀ a₁ hh hi⟩

/-- A triangle is a state-subset transport precisely when its domain arrow
is monic. This property is separate from the arbitrary triangle data. -/
def TransportTriangle.IsSubobject (x : TransportTriangle C) : Prop := Mono x.inclusion

/-- The actual subset-domain triangle category, retaining all comparisons
between admissible objects. -/
abbrev SubsetTransportTriangle (C : Type u) [Category.{v} C] :=
  ObjectProperty.FullSubcategory (TransportTriangle.IsSubobject (C := C))

/-- All subset-domain state transports and exactly their invertible comparisons. -/
abbrev StateTransportGroupoid (C : Type u) [Category.{v} C] := Core (SubsetTransportTriangle C)

/-- Every correct fixed-domain fiber is an object of the main transport groupoid. -/
def subsetTransportObj {D X₀ X₁ : C} (h : X₁ ⟶ X₀) (i : D ⟶ X₀) [Mono i]
    (m : Transport h i) : StateTransportGroupoid C :=
  ⟨⟨{ domain := D, old := X₀, new := X₁, inclusion := i, semantic := h, transport := m },
    (show Mono i from inferInstance)⟩⟩

/-- Inclusion into the ambient triangle groupoid keeps all original map data. -/
def stateTransportForget (C : Type u) [Category.{v} C] :
    StateTransportGroupoid C ⥤ TransportGroupoid C :=
  (ObjectProperty.ι (TransportTriangle.IsSubobject (C := C))).core

/-- Functorial action on the subset-domain category by any mono-preserving
state-map functor; coefficient restriction satisfies this condition below. -/
def subsetTransportMap {C' : Type w} [Category C'] (F : C ⥤ C')
    [F.PreservesMonomorphisms] : SubsetTransportTriangle C ⥤ SubsetTransportTriangle C' where
  obj x := ⟨(TransportTriangle.map F).obj x.obj, by
    letI : Mono x.obj.inclusion := x.property
    change Mono (F.map x.obj.inclusion)
    infer_instance⟩
  map f := ObjectProperty.homMk ((TransportTriangle.map F).map f.hom)
  map_id x := ObjectProperty.hom_ext _ ((TransportTriangle.map F).map_id x.obj)
  map_comp f g := ObjectProperty.hom_ext _ ((TransportTriangle.map F).map_comp f.hom g.hom)

/-- The actual action on all transports and their invertible comparisons. -/
def stateTransportMap {C' : Type w} [Category C'] (F : C ⥤ C')
    [F.PreservesMonomorphisms] : StateTransportGroupoid C ⥤ StateTransportGroupoid C' :=
  (subsetTransportMap F).core

/-- The corrected action agrees with the original three-component triangle map. -/
theorem stateTransportMap_forget {C' : Type w} [Category C'] (F : C ⥤ C')
    [F.PreservesMonomorphisms] :
    stateTransportMap F ⋙ stateTransportForget C' =
      stateTransportForget C ⋙ (TransportTriangle.map F).core := by
  rfl

/-- The specified domain arrow itself, not just its isomorphism class, is
mapped to its actual image under the state-map functor. -/
theorem stateTransportMap_inclusion {C' : Type w} [Category C'] (F : C ⥤ C')
    [F.PreservesMonomorphisms] (x : StateTransportGroupoid C) :
    ((stateTransportMap F).obj x).of.obj.inclusion = F.map x.of.obj.inclusion := rfl

/-- On Type-valued state functors monicity is exactly the componentwise
injectivity required of a subfunctor; no nonempty-index assumption is made. -/
theorem state_subfunctor_iff_injective {B : Type b} [Category.{bh} B]
    {D X : B ⥤ Type s} (i : D ⟶ X) :
    Mono i ↔ ∀ z : B, Function.Injective (i.app z) := by
  exact (NatTrans.mono_iff_mono_app i).trans
    ⟨fun h z => (mono_iff_injective (i.app z)).mp (h z),
      fun h z => (mono_iff_injective (i.app z)).mpr (h z)⟩

/-- Restricting every coefficient algebra preserves an actual subfunctor. -/
theorem mono_transport_precompose {B : Type b} [Category.{bh} B]
    {B' : Type b'} [Category.{bh'} B'] {D X : B ⥤ Type s}
    (i : D ⟶ X) [Mono i] (F : B' ⥤ B) : Mono (whiskerLeft F i) := by
  apply (state_subfunctor_iff_injective _).mpr
  intro z
  exact (state_subfunctor_iff_injective i).mp inferInstance (F.obj z)

/-- Precomposition is mono-preserving on Type-valued state functors, derived
from componentwise injectivity rather than required as an external premise. -/
instance transportPrecompositionPreservesMono {B : Type b} [Category.{bh} B]
    {B' : Type b'} [Category.{bh'} B'] (F : B' ⥤ B) :
    ((whiskeringLeft B' B (Type s)).obj F).PreservesMonomorphisms where
  preserves i := mono_transport_precompose i F

/-- Reindex the actual subset-domain groupoid by precomposing its state functors
and structure maps with the indexing functor. -/
def restrictStateTransportGroupoid {B : Type b} [Category.{bh} B]
    {B' : Type b'} [Category.{bh'} B'] (F : B' ⥤ B) :
    StateTransportGroupoid (B ⥤ Type s) ⥤ StateTransportGroupoid (B' ⥤ Type s) :=
  stateTransportMap ((whiskeringLeft B' B (Type s)).obj F)

/-- Restriction acts on the domain, old states, new states, inclusion,
semantic map, and transport by the actual same whiskering operation. -/
theorem restrictStateTransportGroupoid_components {B : Type b} [Category.{bh} B]
    {B' : Type b'} [Category.{bh'} B'] (F : B' ⥤ B)
    (x : StateTransportGroupoid (B ⥤ Type s)) :
    ((restrictStateTransportGroupoid F).obj x).of.obj.domain = F ⋙ x.of.obj.domain ∧
    ((restrictStateTransportGroupoid F).obj x).of.obj.old = F ⋙ x.of.obj.old ∧
    ((restrictStateTransportGroupoid F).obj x).of.obj.new = F ⋙ x.of.obj.new ∧
    HEq ((restrictStateTransportGroupoid F).obj x).of.obj.inclusion (whiskerLeft F x.of.obj.inclusion) ∧
    HEq ((restrictStateTransportGroupoid F).obj x).of.obj.semantic (whiskerLeft F x.of.obj.semantic) ∧
    HEq ((restrictStateTransportGroupoid F).obj x).of.obj.transport.map (whiskerLeft F x.of.obj.transport.map) := by
  exact ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- Ambient arbitrary-triangle restriction helper; this does not define the
all-state-subset family of Proposition 8.18. -/
def restrictTransportGroupoid {B B' : Type u} [Category.{v} B] [Category.{v} B']
    (F : B' ⥤ B) : TransportGroupoid (B ⥤ Type w) ⥤ TransportGroupoid (B' ⥤ Type w) :=
  (TransportTriangle.map ((whiskeringLeft B' B (Type w)).obj F)).core

/-- Proposition 8.18: all subset-domain state transports over every algebra
above S, with every natural invertible three-component comparison. -/
abbrev AlgebraTransportGroupoid {k : Type u} [CommRing k] (S : CommAlgCat.{u} k) :=
  StateTransportGroupoid (Under S ⥤ Type u)

/-- Coefficient change is actual restriction from `S`-algebras to `T`-algebras. -/
def algebraTransportRestriction {k : Type u} [CommRing k] {S T : CommAlgCat.{u} k}
    (f : S ⟶ T) : AlgebraTransportGroupoid S ⥤ AlgebraTransportGroupoid T :=
  restrictStateTransportGroupoid (Under.map f)

/-- The fixed natural-transfer fiber with a genuine subfunctor embeds into
the moving-data family with exactly its prescribed inclusion and lift. -/
def algebraTransportToMain {k : Type u} [CommRing k] (S : CommAlgCat.{u} k)
    (X₀ X₁ D : CommAlgCat.{u} k ⥤ Type u) (h : X₁ ⟶ X₀) (i : D ⟶ X₀) [Mono i]
    (m : AlgebraTransport S X₀ X₁ D h i) : AlgebraTransportGroupoid S := by
  letI : Mono (whiskerLeft (Under.forget S) i) := mono_transport_precompose i (Under.forget S)
  exact subsetTransportObj (whiskerLeft (Under.forget S) h) (whiskerLeft (Under.forget S) i) m

/-- A fixed natural-transfer fiber restricts to all algebras above the new
coefficient algebra by the same underlying natural transformation. -/
def AlgebraTransport.restrictCoefficient {k : Type u} [CommRing k]
    {S T : CommAlgCat.{u} k} (f : S ⟶ T)
    (X₀ X₁ D : CommAlgCat.{u} k ⥤ Type u) (h : X₁ ⟶ X₀) (i : D ⟶ X₀)
    (m : AlgebraTransport S X₀ X₁ D h i) : AlgebraTransport T X₀ X₁ D h i :=
  m.precompose (Under.map f)

/-- Inclusion of a fixed subfunctor fiber commutes with the actual moving-data
coefficient action, including the specified inclusion itself. -/
theorem algebraTransportToMain_restriction {k : Type u} [CommRing k]
    {S T : CommAlgCat.{u} k} (f : S ⟶ T)
    (X₀ X₁ D : CommAlgCat.{u} k ⥤ Type u) (h : X₁ ⟶ X₀) (i : D ⟶ X₀) [Mono i]
    (m : AlgebraTransport S X₀ X₁ D h i) :
    (algebraTransportRestriction f).obj (algebraTransportToMain S X₀ X₁ D h i m) =
      algebraTransportToMain T X₀ X₁ D h i (m.restrictCoefficient f X₀ X₁ D h i) := by
  rfl

/-- Compatibility existence corollary; the selected coherent unit is
`algebraTransportUnit` in `MonicTransportFamily`. -/
theorem algebraTransportRestriction_id {k : Type u} [CommRing k] (S : CommAlgCat.{u} k) :
    Nonempty (algebraTransportRestriction (𝟙 S) ≅ 𝟭 (AlgebraTransportGroupoid S)) := by
  unfold algebraTransportRestriction
  rw [Under.mapId_eq]
  exact ⟨Iso.refl _⟩

/-- Compatibility existence corollary; the selected coherent comparison is
`algebraTransportComposition` in `MonicTransportFamily`. -/
theorem algebraTransportRestriction_comp {k : Type u} [CommRing k]
    {S T U : CommAlgCat.{u} k} (f : S ⟶ T) (g : T ⟶ U) :
    Nonempty (algebraTransportRestriction (f ≫ g) ≅
      algebraTransportRestriction f ⋙ algebraTransportRestriction g) := by
  unfold algebraTransportRestriction
  rw [Under.mapComp_eq f g]
  exact ⟨Iso.refl _⟩

/-- Reindexing a two-stage transport by precomposition preserves its composite:
the reindexed map composes the whiskered intermediate inclusion with the
second reindexed transport map. -/
theorem transport_comp_precompose {B B' : Type u} [Category B] [Category B']
    {D₀ D₁ X₀ X₁ X₂ : B ⥤ Type v}
    {h₀₁ : X₁ ⟶ X₀} {h₁₂ : X₂ ⟶ X₁} {i₀ : D₀ ⟶ X₀} {i₁ : D₁ ⟶ X₁}
    (m₀₁ : Transport h₀₁ i₀) (m₁₂ : Transport h₁₂ i₁)
    (j : D₀ ⟶ D₁) (hj : j ≫ i₁ = m₀₁.map) (F : B' ⥤ B) :
    ((m₀₁.comp m₁₂ j hj).precompose F).map =
      whiskerLeft F j ≫ (m₁₂.precompose F).map := rfl

namespace TypedTransport

open SHIGURE.SemanticChanges

variable {V W : Type u} [Quiver.{u} V] [Quiver.{u} W]
  {τ : WordTranslation V W} {A : PartialSystem V} {B : PartialSystem W}

/-- Equation (8.3) at every source sort; no operation equations are required of `m`. -/
def Along (h : StateMap τ A B) (D : ∀ s, Set (B.State (τ.onSort s))) :=
  ∀ s, {m : D s → A.State s // ∀ x, h.mapState s (m x) = x.val}

/-- Projection for Theorem 8.16. Extracting the chosen lift on one sort supplies the initial state
for evaluating a word on the specified domain. -/
def Along.map {h : StateMap τ A B} {D : ∀ s, Set (B.State (τ.onSort s))}
    (m : Along h D) (s : V) : D s → A.State s := (m s).val

/-- Pointwise form of equation (8.3). The lift witness recovers the old state under the semantic
map, enabling substitution at the start of a translated word. -/
theorem Along.comm {h : StateMap τ A B} {D : ∀ s, Set (B.State (τ.onSort s))}
    (m : Along h D) (s : V) (x : D s) : h.mapState s (m.map s x) = x.val :=
  (m s).property x

/-- Theorem 8.16: an executable lifted word has an executable translated old word. -/
theorem transported_word_dom (h : StateMap τ A B) (preserves : ForwardSimulation h)
    {D : ∀ s, Set (B.State (τ.onSort s))} (m : Along h D)
    {s t : V} (w : Quiver.Path s t) (x : D s) (hx : (A.run w (m.map s x)).Dom) :
    (B.run (τ.word w) x.val).Dom := by
  have he := run_dom_forward h preserves w (m.map s x) hx
  rw [m.comm s x] at he
  exact he

/-- Theorem 8.16: all observations agree after arbitrary state transport.
The premises on `h` and observations are precisely those of Theorem 7.2. -/
theorem transported_word_observation (h : StateMap τ A B) (preserves : ForwardSimulation h)
    (O : V → Type u) (oA : ∀ s, A.State s → O s)
    (oB : ∀ s, B.State (τ.onSort s) → O s)
    (observes : ∀ s x, oB s (h.mapState s x) = oA s x)
    {D : ∀ s, Set (B.State (τ.onSort s))} (m : Along h D)
    {s t : V} (w : Quiver.Path s t) (x : D s) (hx : (A.run w (m.map s x)).Dom) :
    oA t ((A.run w (m.map s x)).get hx) =
      oB t ((B.run (τ.word w) x.val).get (transported_word_dom h preserves m w x hx)) := by
  have mem := (Part.eq_get_iff_mem _).mp (run_value h preserves w (m.map s x) hx)
  rw [m.comm s x] at mem
  have value := (Part.eq_get_iff_mem (transported_word_dom h preserves m w x hx)).mpr mem
  rw [← value]
  exact (observes t _).symm

/-- Theorem 8.16: generator-domain reflection supplies execution automatically. -/
theorem transported_word_dom_iff (h : StateMap τ A B) (preserves : ForwardSimulation h)
    (reflects : ReflectsDomains h) {D : ∀ s, Set (B.State (τ.onSort s))}
    (m : Along h D) {s t : V} (w : Quiver.Path s t) (x : D s) :
    (A.run w (m.map s x)).Dom ↔ (B.run (τ.word w) x.val).Dom := by
  simpa only [m.comm s x] using run_dom_iff h preserves reflects w (m.map s x)

/-- Theorem 8.16: composable translated state maps compose their transports
when the first image lies in the second transport domain, sort by sort. -/
def Along.comp {Z : Type u} [Quiver.{u} Z] {υ : WordTranslation W Z}
    {A' : PartialSystem V} {B' : PartialSystem W} {C' : PartialSystem Z}
    (h₁₂ : StateMap τ A' B') (h₀₁ : StateMap υ B' C')
    (D₀ : ∀ s, Set (C'.State (υ.onSort (τ.onSort s))))
    (D₁ : ∀ s, Set (B'.State (τ.onSort s)))
    (m₀₁ : ∀ s, {m : D₀ s → B'.State (τ.onSort s) //
      ∀ x, h₀₁.mapState (τ.onSort s) (m x) = x.val})
    (m₁₂ : Along h₁₂ D₁)
    (inside : ∀ s x, (m₀₁ s).val x ∈ D₁ s) : Along (h₁₂.comp h₀₁) D₀ :=
  fun s => ⟨fun x => m₁₂.map s ⟨(m₀₁ s).val x, inside s x⟩, by
    intro x
    change h₀₁.mapState (τ.onSort s)
      (h₁₂.mapState s (m₁₂.map s ⟨(m₀₁ s).val x, inside s x⟩)) = _
    rw [m₁₂.comm]
    exact (m₀₁ s).property x⟩

/-- Theorem 8.16: the composite semantic map preserves the actual composite
word translation. Both simulation hypotheses are inherited from Theorem 7.2. -/
theorem composite_forward {Z : Type u} [Quiver.{u} Z] {υ : WordTranslation W Z}
    {A' : PartialSystem V} {B' : PartialSystem W} {C' : PartialSystem Z}
    (h₁₂ : StateMap τ A' B') (h₀₁ : StateMap υ B' C')
    (h₁₂_preserves : ForwardSimulation h₁₂) (h₀₁_preserves : ForwardSimulation h₀₁) :
    ForwardSimulation (h₁₂.comp h₀₁) := by
  intro s t e x hx
  obtain ⟨hy, value⟩ := h₁₂_preserves e x hx
  refine ⟨run_dom_forward h₀₁ h₀₁_preserves (τ.onEdge e) (h₁₂.mapState s x) hy, ?_⟩
  change h₀₁.mapState (τ.onSort t) (h₁₂.mapState t ((A'.step e x).get hx)) = _
  rw [value]
  exact run_value h₀₁ h₀₁_preserves (τ.onEdge e) (h₁₂.mapState s x) hy

end TypedTransport

end SHIGURE.ConstrainedChanges
