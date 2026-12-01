import Formal.SHIGURE.Part3.QuotientsSymmetry.QuotientRepairs
import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! # Preserving sections and commuting idempotents

Definition 9.7 and Theorem 9.8 retain arbitrary comparison maps. In particular,
the idempotent category below is not the Karoubi envelope: its arrows only
commute with the idempotents, and its identities are identities of the ambient
objects. The actual inverse construction for unary systems takes the image.

## Implementation notes

The split diagrams and their functor transport are defined for any category.
Image construction, and the equivalence that uses it, are proved in the actual
unary-system category. No idempotent-completeness certificate is an input to
the Chapter 9 theorem.
-/

universe u v w

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- Definition 9.7: split-quotient data, expressed in any category.
The sole equation is the preserving-section equation; `toSplitEpi` connects it to mathlib. -/
structure Splitting where
  /-- Original object. -/
  source : C
  /-- The represented quotient. -/
  target : C
  /-- Quotient arrow. -/
  q : source ⟶ target
  /-- Preserving representative selection. -/
  s : target ⟶ source
  /-- The section equation, in categorical composition order. -/
  section_q : s ≫ q = 𝟙 target

namespace Splitting

variable {C}

/-- API for Definition 9.7: the identity quotient and section form a splitting on every object. -/
def identity (S : C) : Splitting C where
  source := S
  target := S
  q := 𝟙 S
  s := 𝟙 S
  section_q := Category.id_comp _

/-- Definition 9.7, equation (9.5): a comparison consists of the quotient and section squares.
Both state maps are arbitrary semantic arrows, as required by Theorem 9.8. -/
@[ext]
structure Hom (Z Z' : Splitting C) where
  /-- The comparison on original states. -/
  sourceMap : Z.source ⟶ Z'.source
  /-- The comparison on quotient states. -/
  targetMap : Z.target ⟶ Z'.target
  /-- The quotient square. -/
  quotient_comm : Z.q ≫ targetMap = sourceMap ≫ Z'.q
  /-- The section square. -/
  section_comm : Z.s ≫ sourceMap = targetMap ≫ Z'.s

/-- Definition 9.7: the category used on the splitting side of Theorem 9.8.
Its arrows are all pairs satisfying equation (9.5), including noninvertible comparisons. -/
instance category : Category (Splitting C) where
  Hom := Hom
  id Z := ⟨𝟙 Z.source, 𝟙 Z.target, by simp, by simp⟩
  comp f g :=
    { sourceMap := f.sourceMap ≫ g.sourceMap
      targetMap := f.targetMap ≫ g.targetMap
      quotient_comm := by rw [← Category.assoc, f.quotient_comm]; simp only [Category.assoc, g.quotient_comm]
      section_comm := by rw [← Category.assoc, f.section_comm]; simp only [Category.assoc, g.section_comm] }
  id_comp := by intros; apply Hom.ext <;> simp
  comp_id := by intros; apply Hom.ext <;> simp
  assoc := by intros; apply Hom.ext <;> simp [Category.assoc]

/-- API for `Splitting`: interpret Definition 9.7 as mathlib `SplitEpi` data.
The required retraction equation is exactly the stored section equation. -/
def toSplitEpi (Z : Splitting C) : SplitEpi Z.q where
  section_ := Z.s
  id := Z.section_q

/-- Theorem 9.8 proof API: the split composite is idempotent by the section equation.
This supplies the idempotence field of `splittingToIdempotent`. -/
theorem composite_idempotent (Z : Splitting C) : (Z.q ≫ Z.s) ≫ (Z.q ≫ Z.s) = Z.q ≫ Z.s := by
  simp only [Category.assoc, ← Category.assoc Z.s Z.q Z.s, Z.section_q, Category.id_comp]

end Splitting

/-- Definition 9.7: an ambient preserving endomorphism with its idempotence equation.
`Hom` uses the commuting comparisons of the text. -/
structure CommutingIdempotent where
  /-- The original state object. -/
  source : C
  /-- The preserving endomorphism. -/
  map : source ⟶ source
  /-- Its idempotence equation. -/
  idempotent : map ≫ map = map

namespace CommutingIdempotent

variable {C}

/-- API for Definition 9.7: the ambient identity gives a preserving idempotent on every object. -/
def identity (S : C) : CommutingIdempotent C where
  source := S
  map := 𝟙 S
  idempotent := Category.id_comp _

/-- Definition 9.7: a semantic comparison commuting with the two idempotents.
This is the comparison relation required on the idempotent side of Theorem 9.8. -/
@[ext]
structure Hom (N N' : CommutingIdempotent C) where
  /-- The ambient semantic comparison. -/
  map : N.source ⟶ N'.source
  /-- Equation `fN=N'f` in categorical composition order. -/
  comm : N.map ≫ map = map ≫ N'.map

/-- Definition 9.7: commuting comparisons form the idempotent category of Theorem 9.8.
Composition and identities are inherited from the ambient category. -/
instance category : Category (CommutingIdempotent C) where
  Hom := Hom
  id N := ⟨𝟙 N.source, by simp⟩
  comp f g := ⟨f.map ≫ g.map, by
    rw [← Category.assoc, f.comm]
    simp only [Category.assoc, g.comm]⟩
  id_comp := by intros; apply Hom.ext; simp
  comp_id := by intros; apply Hom.ext; simp
  assoc := by intros; apply Hom.ext; simp [Category.assoc]

end CommutingIdempotent

/-- Theorem 9.8, equation (9.6): take the split composite on objects and the source map on arrows.
The two comparison squares prove commutation; `splittingToIdempotent_isEquivalence` proves
that this functor recovers the entire comparison category. -/
def splittingToIdempotent : Splitting C ⥤ CommutingIdempotent C where
  obj Z := ⟨Z.source, Z.q ≫ Z.s, Z.composite_idempotent⟩
  map f := ⟨f.sourceMap, by
    rw [Category.assoc, f.section_comm, ← Category.assoc, f.quotient_comm]
    simp only [Category.assoc]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Recover the quotient comparison from a commuting ambient comparison. -/
private def splittingComparison {Z Z' : Splitting C}
    (f : (splittingToIdempotent C).obj Z ⟶ (splittingToIdempotent C).obj Z') : Z ⟶ Z' where
  sourceMap := f.map
  targetMap := Z.s ≫ f.map ≫ Z'.q
  quotient_comm := by
    have hf : (Z.q ≫ Z.s) ≫ f.map = f.map ≫ (Z'.q ≫ Z'.s) := f.comm
    have h := congrArg (fun k => k ≫ Z'.q) hf
    simpa only [Category.assoc, Z'.section_q, Category.comp_id] using h
  section_comm := by
    have hf : (Z.q ≫ Z.s) ≫ f.map = f.map ≫ (Z'.q ≫ Z'.s) := f.comm
    have h := congrArg (fun k => Z.s ≫ k) hf
    simpa only [← Category.assoc, Z.section_q, Category.id_comp] using h

/-- The section square determines the quotient comparison uniquely. -/
private theorem splitting_targetMap_eq {Z Z' : Splitting C} (f : Z ⟶ Z') :
    f.targetMap = Z.s ≫ f.sourceMap ≫ Z'.q := by
  rw [← Category.assoc, f.section_comm, Category.assoc, Z'.section_q,
    Category.comp_id]

/-- The full comparison correspondence uses arbitrary, possibly noninvertible arrows. -/
private def splittingFullyFaithful : (splittingToIdempotent C).FullyFaithful where
  preimage := splittingComparison C
  map_preimage _ := rfl
  preimage_map f := by
    apply Splitting.Hom.ext
    · rfl
    · exact (splitting_targetMap_eq C f).symm

variable {E O : Type u}

namespace CommutingIdempotent

/-- Theorem 9.8 inverse-construction API: idempotence fixes each state in the actual image.
This proves the section equation for `imageSplitting`. -/
theorem image_fixed (N : CommutingIdempotent (UnarySystem E O))
    (x : Set.range N.map.toFun) : N.map.toFun x.val = x.val := by
  rcases x.property with ⟨y, hy⟩
  rw [← hy]
  exact congrArg (fun f : N.source ⟶ N.source => f.toFun y) N.idempotent

/-- Theorem 9.8 inverse-construction API: preservation of each named operation makes the
actual image operation-closed, providing the carrier proof used by `imageSystem`. -/
theorem image_operation_mem (N : CommutingIdempotent (UnarySystem E O)) (e : E)
    (x : Set.range N.map.toFun) : N.source.operation e x.val ∈ Set.range N.map.toFun := by
  rcases x.property with ⟨y, hy⟩
  exact ⟨N.source.operation e y, by rw [N.map.operation_comm, hy]⟩

/-- Theorem 9.8 inverse object: the actual image with restricted operations and observations.
Closure follows from `image_operation_mem`; the original state set may be empty. -/
def imageSystem (N : CommutingIdempotent (UnarySystem E O)) : UnarySystem E O where
  State := Set.range N.map.toFun
  operation e x := ⟨N.source.operation e x.val, N.image_operation_mem e x⟩
  observe x := N.source.observe x.val

/-- Theorem 9.8 inverse-construction API: restrict the idempotent codomain to `imageSystem`.
Operation and observation preservation are inherited from the given semantic endomorphism. -/
def imageProjection (N : CommutingIdempotent (UnarySystem E O)) : N.source ⟶ N.imageSystem where
  toFun x := ⟨N.map.toFun x, ⟨x, rfl⟩⟩
  operation_comm e x := Subtype.ext (N.map.operation_comm e x)
  observe_comm x := N.map.observe_comm x

/-- Theorem 9.8 inverse-construction API: include `imageSystem` into the original system.
The restricted operations and observations make this inclusion a semantic arrow. -/
def imageInclusion (N : CommutingIdempotent (UnarySystem E O)) : N.imageSystem ⟶ N.source where
  toFun := Subtype.val
  operation_comm _ _ := rfl
  observe_comm _ := rfl

/-- Theorem 9.8 inverse-construction API: `image_fixed` proves the preserving-section equation.
This supplies the section field of `imageSplitting` from the given idempotence equation. -/
theorem image_section_q (N : CommutingIdempotent (UnarySystem E O)) :
    N.imageInclusion ≫ N.imageProjection = 𝟙 N.imageSystem := by
  apply UnarySystem.Hom.ext
  funext x
  apply Subtype.ext
  exact N.image_fixed x

/-- Theorem 9.8 inverse object: the projection and inclusion of the actual image form a splitting.
All splitting data is constructed from the preserving idempotent. -/
def imageSplitting (N : CommutingIdempotent (UnarySystem E O)) : Splitting (UnarySystem E O) where
  source := N.source
  target := N.imageSystem
  q := N.imageProjection
  s := N.imageInclusion
  section_q := N.image_section_q

/-- Theorem 9.8 round-trip API: projecting to the image and including it recovers the original
endomorphism. This identifies the split composite of `imageSplitting`. -/
theorem image_composite (N : CommutingIdempotent (UnarySystem E O)) :
    N.imageProjection ≫ N.imageInclusion = N.map := by
  rfl

/-- Theorem 9.8 inverse-arrow API: a commuting comparison maps the actual image into
its target image. Commutation supplies the image witness; no inverse to the comparison is used. -/
theorem comparison_image_mem {N N' : CommutingIdempotent (UnarySystem E O)}
    (f : N ⟶ N') (x : Set.range N.map.toFun) :
    f.map.toFun x.val ∈ Set.range N'.map.toFun := by
  rcases x.property with ⟨y, hy⟩
  refine ⟨f.map.toFun y, ?_⟩
  have hf := congrArg (fun k : N.source ⟶ N'.source => k.toFun y) f.comm
  change f.map.toFun (N.map.toFun y) = N'.map.toFun (f.map.toFun y) at hf
  rw [← hf, hy]

/-- Theorem 9.8 inverse arrow: retain the ambient comparison on original states and restrict
its actual state function to the two images on quotient states. -/
def imageComparison {N N' : CommutingIdempotent (UnarySystem E O)} (f : N ⟶ N') :
    N.imageSplitting ⟶ N'.imageSplitting where
  sourceMap := f.map
  targetMap :=
    { toFun := fun x => ⟨f.map.toFun x.val, comparison_image_mem f x⟩
      operation_comm := fun e x => Subtype.ext (f.map.operation_comm e x.val)
      observe_comm := fun x => f.map.observe_comm x.val }
  quotient_comm := by
    apply UnarySystem.Hom.ext
    funext x
    apply Subtype.ext
    exact congrArg (fun k : N.source ⟶ N'.source => k.toFun x) f.comm
  section_comm := by
    apply UnarySystem.Hom.ext
    rfl

/-- Computation API for Theorem 9.8's inverse arrow: the quotient comparison is the actual
restriction of the given state function at every point of the image. -/
@[simp] theorem imageComparison_targetMap_toFun
    {N N' : CommutingIdempotent (UnarySystem E O)} (f : N ⟶ N')
    (x : Set.range N.map.toFun) :
    ((imageComparison f).targetMap.toFun x).val = f.map.toFun x.val := rfl

end CommutingIdempotent

/-- Theorem 9.8 inverse functor: send each idempotent to its actual image splitting and each
commuting comparison to its restriction, with arbitrary noninvertible comparisons retained. -/
def idempotentToSplitting :
    CommutingIdempotent (UnarySystem E O) ⥤ Splitting (UnarySystem E O) where
  obj N := N.imageSplitting
  map f := CommutingIdempotent.imageComparison f
  map_id N := by
    apply Splitting.Hom.ext
    · rfl
    · apply UnarySystem.Hom.ext
      rfl
  map_comp f g := by
    apply Splitting.Hom.ext
    · rfl
    · apply UnarySystem.Hom.ext
      rfl

/-- Theorem 9.8 inverse-functor API: its original-state comparison is exactly the given arrow. -/
@[simp] theorem idempotentToSplitting_map_sourceMap
    {N N' : CommutingIdempotent (UnarySystem E O)} (f : N ⟶ N') :
    (idempotentToSplitting.map f).sourceMap = f.map := rfl

/-- Theorem 9.8 inverse-functor computation: its quotient-state comparison is the actual
restriction of the given arrow to the image, point by point. -/
@[simp] theorem idempotentToSplitting_map_targetMap_toFun
    {N N' : CommutingIdempotent (UnarySystem E O)} (f : N ⟶ N')
    (x : Set.range N.map.toFun) :
    ((idempotentToSplitting.map f).targetMap.toFun x).val = f.map.toFun x.val := rfl

/-- Theorem 9.8 splitting round trip: the source component is identity and the quotient
component sends `y` to the image point represented by `s(y)`. Full faithfulness constructs
this isomorphism, and the comparison squares prove naturality for every comparison. -/
def splittingImageUnitIso : 𝟭 (Splitting (UnarySystem E O)) ≅
    splittingToIdempotent (UnarySystem E O) ⋙ idempotentToSplitting :=
  NatIso.ofComponents
    (fun Z => (splittingFullyFaithful (UnarySystem E O)).preimageIso (Iso.refl _))
    (fun f => by
      apply (splittingFullyFaithful (UnarySystem E O)).map_injective
      apply CommutingIdempotent.Hom.ext
      apply UnarySystem.Hom.ext
      rfl)

/-- Theorem 9.8 unit computation: the original-state comparison of the round trip is identity. -/
@[simp] theorem splittingImageUnitIso_sourceMap (Z : Splitting (UnarySystem E O)) :
    (splittingImageUnitIso.hom.app Z).sourceMap = 𝟙 Z.source := rfl

/-- Theorem 9.8 unit computation: the quotient component is the text's map `j(y)=s(y)`
into the actual image of the split composite. The section equation proves its value formula. -/
@[simp] theorem splittingImageUnitIso_targetMap_toFun
    (Z : Splitting (UnarySystem E O)) (y : Z.target.State) :
    ((splittingImageUnitIso.hom.app Z).targetMap.toFun y).val = Z.s.toFun y := by
  change Z.s.toFun (Z.q.toFun (Z.s.toFun y)) = Z.s.toFun y
  exact congrArg Z.s.toFun
    (congrArg (fun k : Z.target ⟶ Z.target => k.toFun y) Z.section_q)

/-- Theorem 9.8 inverse-unit computation: recover quotient states by applying the original
quotient map to the underlying point of the actual image. -/
@[simp] theorem splittingImageUnitIso_inv_targetMap_toFun
    (Z : Splitting (UnarySystem E O))
    (x : Set.range (Z.q ≫ Z.s).toFun) :
    (splittingImageUnitIso.inv.app Z).targetMap.toFun x = Z.q.toFun x.val := rfl

/-- Theorem 9.8 idempotent round trip: projection followed by image inclusion recovers the
original idempotent, and its identity comparison is natural for every commuting arrow. -/
def splittingImageCounitIso :
    idempotentToSplitting ⋙ splittingToIdempotent (UnarySystem E O) ≅
      𝟭 (CommutingIdempotent (UnarySystem E O)) :=
  NatIso.ofComponents (fun N => Iso.refl N) (fun f => by
    apply CommutingIdempotent.Hom.ext
    apply UnarySystem.Hom.ext
    rfl)

/-- Theorem 9.8 counit computation: the ambient state comparison is the identity. -/
@[simp] theorem splittingImageCounitIso_map (N : CommutingIdempotent (UnarySystem E O)) :
    (splittingImageCounitIso.hom.app N).map = 𝟙 N.source := rfl

/-- Theorem 9.8: equation (9.6) is fully faithful and essentially surjective in `UnarySystem`.
The comparison inverse is constructed from the two sections, and `imageSplitting`
provides every object preimage from the actual idempotent. -/
theorem splittingToIdempotent_isEquivalence :
    (splittingToIdempotent (UnarySystem E O)).IsEquivalence := by
  exact
    { faithful := (splittingFullyFaithful (UnarySystem E O)).faithful
      full := (splittingFullyFaithful (UnarySystem E O)).full
      essSurj := ⟨fun N => ⟨N.imageSplitting, ⟨eqToIso (by cases N; rfl)⟩⟩⟩ }

/-- Theorem 9.8: the entire splitting and commuting-idempotent categories are equivalent.
The inverse is the actual image functor, with the explicit round-trip natural isomorphisms
`splittingImageUnitIso` and `splittingImageCounitIso`. -/
noncomputable def splittingIdempotentEquivalence :
    Splitting (UnarySystem E O) ≌ CommutingIdempotent (UnarySystem E O) where
  functor := splittingToIdempotent (UnarySystem E O)
  inverse := idempotentToSplitting
  unitIso := splittingImageUnitIso
  counitIso := splittingImageCounitIso
  functor_unitIso_comp Z := by
    apply CommutingIdempotent.Hom.ext
    apply UnarySystem.Hom.ext
    rfl

/-- Theorem 9.8 inverse API: the equivalence's actual image inverse is isomorphic to
`imageSplitting`; the inverse functor already has exactly that object. -/
theorem splittingIdempotentEquivalence_inverse_iso
    (N : CommutingIdempotent (UnarySystem E O)) :
    Nonempty (splittingIdempotentEquivalence.inverse.obj N ≅ N.imageSplitting) := by
  exact ⟨Iso.refl _⟩

/-- Theorem 9.8: the split composite and quotient have equal kernels on original states.
The section equation recovers quotient equality from split-composite equality. -/
theorem splitting_kernel_eq (Z : Splitting (UnarySystem E O)) :
    Setoid.ker (Z.q ≫ Z.s).toFun = Setoid.ker Z.q.toFun := by
  have hq (x : Z.target.State) : Z.q.toFun (Z.s.toFun x) = x :=
    congrArg (fun f : Z.target ⟶ Z.target => f.toFun x) Z.section_q
  apply Setoid.ext
  intro x y
  change Z.s.toFun (Z.q.toFun x) = Z.s.toFun (Z.q.toFun y) ↔
    Z.q.toFun x = Z.q.toFun y
  constructor
  · intro h
    simpa only [hq] using congrArg Z.q.toFun h
  · exact congrArg Z.s.toFun

/-- Theorem 9.8 requirement API: any relation is identified by the quotient exactly when it is
identified by the split composite. The section equation supplies the reverse implication. -/
theorem splitting_requirement_iff (Z : Splitting (UnarySystem E O))
    (R : Z.source.State → Z.source.State → Prop) :
    (∀ x y, R x y → Z.q.toFun x = Z.q.toFun y) ↔
      ∀ x y, R x y → (Z.q ≫ Z.s).toFun x = (Z.q ≫ Z.s).toFun y := by
  have hq (x : Z.target.State) : Z.q.toFun (Z.s.toFun x) = x :=
    congrArg (fun f : Z.target ⟶ Z.target => f.toFun x) Z.section_q
  constructor
  · intro h x y hxy
    exact congrArg Z.s.toFun (h x y hxy)
  · intro h x y hxy
    simpa only [UnarySystem.comp_toFun, hq] using congrArg Z.q.toFun (h x y hxy)

/-- Theorem 9.8 fixed-requirement API: splittings whose source equals `A` and whose quotient
identifies every pair in `R`. The source equality transports states before testing the kernel. -/
def requiredSplittingProperty (A : UnarySystem E O) (R : A.State → A.State → Prop) :
    ObjectProperty (Splitting (UnarySystem E O)) := fun Z =>
  ∃ h : Z.source = A, ∀ x y, R x y →
    ((eqToHom h.symm : A ⟶ Z.source) ≫ Z.q).toFun x =
      ((eqToHom h.symm : A ⟶ Z.source) ≫ Z.q).toFun y

/-- Theorem 9.8 fixed-requirement API: idempotents whose source equals `A` and which identify
every pair in `R`, after transporting states along that source equality. -/
def requiredIdempotentProperty (A : UnarySystem E O) (R : A.State → A.State → Prop) :
    ObjectProperty (CommutingIdempotent (UnarySystem E O)) := fun N =>
  ∃ h : N.source = A, ∀ x y, R x y →
    ((eqToHom h.symm : A ⟶ N.source) ≫ N.map).toFun x =
      ((eqToHom h.symm : A ⟶ N.source) ≫ N.map).toFun y

/-- Theorem 9.8 restriction API: the split-composite functor preserves the independently defined
fixed-source requirement predicates. Applying the section preserves each quotient equality. -/
theorem requiredSplitting_maps (A : UnarySystem E O) (R : A.State → A.State → Prop)
    (Z : Splitting (UnarySystem E O)) (h : requiredSplittingProperty A R Z) :
    requiredIdempotentProperty A R ((splittingToIdempotent (UnarySystem E O)).obj Z) := by
  rcases h with ⟨hsource, hR⟩
  refine ⟨hsource, ?_⟩
  intro x y hxy
  exact congrArg Z.s.toFun (hR x y hxy)

/-- Theorem 9.8 fixed-requirement category: the full subcategory selected by
`requiredSplittingProperty`, retaining all equation (9.5) comparisons between its objects. -/
abbrev RequiredSplitting (A : UnarySystem E O) (R : A.State → A.State → Prop) :=
  (requiredSplittingProperty A R).FullSubcategory

/-- Theorem 9.8 fixed-requirement category: the full subcategory selected by
`requiredIdempotentProperty`, retaining all commuting comparisons between its objects. -/
abbrev RequiredIdempotent (A : UnarySystem E O) (R : A.State → A.State → Prop) :=
  (requiredIdempotentProperty A R).FullSubcategory

/-- Theorem 9.8 fixed-requirement functor: restrict equation (9.6) using
`requiredSplitting_maps`; arrow maps are inherited from the ambient splitting functor. -/
def requiredSplittingToIdempotent (A : UnarySystem E O) (R : A.State → A.State → Prop) :
    RequiredSplitting A R ⥤ RequiredIdempotent A R where
  obj Z := ⟨(splittingToIdempotent (UnarySystem E O)).obj Z.obj,
    requiredSplitting_maps A R Z.obj Z.property⟩
  map f := ⟨(splittingToIdempotent (UnarySystem E O)).map f.hom⟩
  map_id := by intros; apply ObjectProperty.hom_ext; rfl
  map_comp := by intros; apply ObjectProperty.hom_ext; rfl

/-- Theorem 9.8 fixed-requirement claim: the restricted functor is fully faithful and essentially
surjective. The ambient comparison inverse and actual image splitting discharge these
properties for every source `A` and relation `R`. -/
theorem requiredSplittingToIdempotent_isEquivalence (A : UnarySystem E O)
    (R : A.State → A.State → Prop) : (requiredSplittingToIdempotent A R).IsEquivalence := by
  let F := requiredSplittingToIdempotent A R
  let ff : F.FullyFaithful :=
    { preimage := fun f => ⟨splittingComparison (UnarySystem E O) f.hom⟩
      map_preimage := fun f => by apply ObjectProperty.hom_ext; rfl
      preimage_map := fun f => by
        apply ObjectProperty.hom_ext
        exact (splittingFullyFaithful (UnarySystem E O)).preimage_map f.hom }
  refine { faithful := ff.faithful, full := ff.full, essSurj := ⟨?_⟩ }
  intro N
  have hprop : requiredSplittingProperty A R N.obj.imageSplitting := by
    rcases N.property with ⟨hsource, hR⟩
    refine ⟨hsource, ?_⟩
    intro x y hxy
    apply Subtype.ext
    exact hR x y hxy
  refine ⟨⟨N.obj.imageSplitting, hprop⟩, ⟨eqToIso ?_⟩⟩
  apply ObjectProperty.FullSubcategory.ext
  rfl

/-- Theorem 9.8 fixed-requirement equivalence, obtained from
`requiredSplittingToIdempotent_isEquivalence` with all ambient comparison arrows retained. -/
noncomputable def requiredSplittingIdempotentEquivalence (A : UnarySystem E O)
    (R : A.State → A.State → Prop) : RequiredSplitting A R ≌ RequiredIdempotent A R := by
  letI := requiredSplittingToIdempotent_isEquivalence A R
  exact (requiredSplittingToIdempotent A R).asEquivalence

variable {C}
variable {D : Type w} [Category D]

/-- Chapter 9.3 final paragraph: any functor transports Definition 9.7 splitting data and
equation (9.5) comparisons. Functoriality transports the section equation. -/
def Splitting.mapFunctor (F : C ⥤ D) : Splitting C ⥤ Splitting D where
  obj Z :=
    { source := F.obj Z.source
      target := F.obj Z.target
      q := F.map Z.q
      s := F.map Z.s
      section_q := by rw [← F.map_comp, Z.section_q, F.map_id] }
  map {Z Z'} f :=
    { sourceMap := F.map f.sourceMap
      targetMap := F.map f.targetMap
      quotient_comm := by
        change F.map Z.q ≫ F.map f.targetMap = F.map f.sourceMap ≫ F.map Z'.q
        rw [← F.map_comp, f.quotient_comm, F.map_comp]
      section_comm := by
        change F.map Z.s ≫ F.map f.sourceMap = F.map f.targetMap ≫ F.map Z'.s
        rw [← F.map_comp, f.section_comm, F.map_comp] }
  map_id Z := by
    apply Splitting.Hom.ext
    · change F.map (𝟙 Z.source) = 𝟙 (F.obj Z.source)
      exact F.map_id Z.source
    · change F.map (𝟙 Z.target) = 𝟙 (F.obj Z.target)
      exact F.map_id Z.target
  map_comp f g := by
    apply Splitting.Hom.ext
    · change F.map (f.sourceMap ≫ g.sourceMap) = F.map f.sourceMap ≫ F.map g.sourceMap
      exact F.map_comp f.sourceMap g.sourceMap
    · change F.map (f.targetMap ≫ g.targetMap) = F.map f.targetMap ≫ F.map g.targetMap
      exact F.map_comp f.targetMap g.targetMap

/-- Definition 9.7 fixed-quotient API: all semantic sections of the specified arrow `q`.
This is the domain and codomain of the Chapter 9.3 section-recovery correspondence. -/
abbrev PreservingSection {S Q : C} (q : S ⟶ Q) := { s : Q ⟶ S // s ≫ q = 𝟙 Q }

/-- Chapter 9.3 final paragraph: apply a functor to every preserving section of a fixed quotient.
The mapped section equation follows from preservation of composition and identities. -/
def mapPreservingSection (F : C ⥤ D) {S Q : C} (q : S ⟶ Q) :
    PreservingSection q → PreservingSection (F.map q) :=
  fun s => ⟨F.map s.val, by rw [← F.map_comp, s.property, F.map_id]⟩

/-- Chapter 9.3 final paragraph: a fully faithful functor recovers all preserving sections of `q`.
Fullness constructs the preimage arrow, while faithfulness reflects its section equation
and distinguishes the recovered sections. -/
theorem mapPreservingSection_bijective (F : C ⥤ D) [F.Full] [F.Faithful]
    {S Q : C} (q : S ⟶ Q) : Function.Bijective (mapPreservingSection F q) := by
  constructor
  · intro s t h
    apply Subtype.ext
    apply F.map_injective
    exact congrArg Subtype.val h
  · intro s
    refine ⟨⟨F.preimage s.val, ?_⟩, ?_⟩
    · apply F.map_injective
      simpa only [F.map_comp, F.map_preimage, F.map_id] using s.property
    · apply Subtype.ext
      exact F.map_preimage s.val

/-- Chapter 9.3 section-recovery API: package `mapPreservingSection_bijective` as an equivalence
of all preserving sections of `q` and `F.map q`, under the stated full-faithfulness hypotheses. -/
noncomputable def preservingSectionEquiv (F : C ⥤ D) [F.Full] [F.Faithful]
    {S Q : C} (q : S ⟶ Q) : PreservingSection q ≃ PreservingSection (F.map q) :=
  Equiv.ofBijective (mapPreservingSection F q) (mapPreservingSection_bijective F q)



end SHIGURE.QuotientsSymmetry
