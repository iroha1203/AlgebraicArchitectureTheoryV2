import Formal.SHIGURE.Part3.QuotientsSymmetry.SplittingIdempotents
import Mathlib.CategoryTheory.Groupoid.Discrete

/-! # Strictly fixed-source splittings

Chapter 9.3 fixes the original object and its comparison component. Objects
are actual split arrows out of that object; arrows are the two comparison
squares with original-state component equal to the identity. The resulting
groupoid is classified by preserving idempotents for unary systems.

## Implementation notes

`RequiredSplitting` retains arbitrary original-state comparisons and is a
full subcategory. It does not supply this fixed-component groupoid. The
explicit quotient comparison below is unique and has a constructed inverse;
discreteness follows from the split equation rather than a restriction of
arrows by definition. The inverse on idempotents uses the existing actual
image construction of Theorem 9.8.
-/

universe u v

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Chapter 9.3: the split-arrow data with original object strictly fixed. -/
structure FixedSourceSplitting (S : C) where
  /-- The quotient may vary. -/
  target : C
  /-- Quotient arrow from the fixed original object. -/
  q : S ⟶ target
  /-- Preserving representative selection. -/
  s : target ⟶ S
  /-- The sole split equation from Definition 9.7. -/
  section_q : s ≫ q = 𝟙 target

namespace FixedSourceSplitting

variable {S : C}

/-- Definition 9.7 API: forget strict fixation while retaining all split data. -/
@[simps]
def toSplitting (Z : FixedSourceSplitting S) : Splitting C :=
  ⟨S, Z.target, Z.q, Z.s, Z.section_q⟩

/-- Chapter 9.3: both comparison squares, with original-state component the identity. -/
@[ext]
structure Hom (Z Z' : FixedSourceSplitting S) where
  /-- The quotient-state comparison. -/
  map : Z.target ⟶ Z'.target
  /-- The quotient square after strict fixation of the original object. -/
  quotient_comm : Z.q ≫ map = Z'.q
  /-- The section square after strict fixation of the original object. -/
  section_comm : Z.s = map ≫ Z'.s

/-- The actual fixed-source comparisons are closed under identities and composition. -/
instance category : Category (FixedSourceSplitting S) where
  Hom := Hom
  id Z := ⟨𝟙 Z.target, Category.comp_id _, (Category.id_comp _).symm⟩
  comp f g := ⟨f.map ≫ g.map, by rw [← Category.assoc, f.quotient_comm, g.quotient_comm],
    by rw [Category.assoc, ← g.section_comm, ← f.section_comm]⟩
  id_comp := by intros; apply Hom.ext; exact Category.id_comp _
  comp_id := by intros; apply Hom.ext; exact Category.comp_id _
  assoc := by intros; apply Hom.ext; exact Category.assoc _ _ _

/-- Comparison API: the section and quotient squares determine the entire comparison. -/
theorem hom_map_eq {Z Z' : FixedSourceSplitting S} (f : Z ⟶ Z') :
    f.map = Z.s ≫ Z'.q := by
  calc
    f.map = (Z.s ≫ Z.q) ≫ f.map := by rw [Z.section_q, Category.id_comp]
    _ = Z.s ≫ Z'.q := by rw [Category.assoc, f.quotient_comm]

/-- Fixed-source comparisons are unique when they exist. -/
instance homSubsingleton (Z Z' : FixedSourceSplitting S) : Subsingleton (Z ⟶ Z') :=
  ⟨fun f g => Hom.ext ((hom_map_eq f).trans (hom_map_eq g).symm)⟩

/-- Equation (9.6) API: every fixed-source comparison preserves the split composite. -/
theorem composite_eq_of_hom {Z Z' : FixedSourceSplitting S} (f : Z ⟶ Z') :
    Z.q ≫ Z.s = Z'.q ≫ Z'.s := by
  rw [f.section_comm, ← Category.assoc, f.quotient_comm]

/-- Comparison API: equal split composites construct the unique quotient comparison. -/
def homOfCompositeEq {Z Z' : FixedSourceSplitting S}
    (h : Z.q ≫ Z.s = Z'.q ≫ Z'.s) : Z ⟶ Z' where
  map := Z.s ≫ Z'.q
  quotient_comm := by
    rw [← Category.assoc, h, Category.assoc, Z'.section_q, Category.comp_id]
  section_comm := by
    rw [Category.assoc, ← h, ← Category.assoc, Z.section_q, Category.id_comp]

/-- Chapter 9.3: inversion is constructed from the two split arrows. -/
instance groupoid : Groupoid (FixedSourceSplitting S) where
  toCategory := category
  inv f := homOfCompositeEq (composite_eq_of_hom f).symm
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

/-- Definition 9.7 API: strictly fixed comparisons are actual splitting comparisons. -/
@[simps]
def forget : FixedSourceSplitting S ⥤ Splitting C where
  obj := toSplitting
  map {Z Z'} f :=
    { sourceMap := 𝟙 S
      targetMap := f.map
      quotient_comm := by
        change Z.q ≫ f.map = 𝟙 S ≫ Z'.q
        rw [Category.id_comp]
        exact f.quotient_comm
      section_comm := by
        change Z.s ≫ 𝟙 S = f.map ≫ Z'.s
        rw [Category.comp_id]
        exact f.section_comm }
  map_id _ := rfl
  map_comp _ _ := by
    apply Splitting.Hom.ext
    · exact (Category.id_comp _).symm
    · rfl

end FixedSourceSplitting

/-- Chapter 9.3: preserving idempotents on a specified original object.
The subtype equation is the defining equation of a preserving idempotent. -/
abbrev FixedSourceIdempotent (S : C) := {N : S ⟶ S // N ≫ N = N}

namespace FixedSourceSplitting

variable {S : C}

/-- Equation (9.6) with original object fixed: read the preserving composite `N=sq`. -/
def idempotent (Z : FixedSourceSplitting S) : FixedSourceIdempotent S :=
  ⟨Z.q ≫ Z.s, Z.toSplitting.composite_idempotent⟩

/-- Chapter 9.3: all comparisons map to equality of preserving idempotents. -/
def toIdempotents (S : C) :
    FixedSourceSplitting S ⥤ Discrete (FixedSourceIdempotent S) where
  obj Z := Discrete.mk Z.idempotent
  map f := Discrete.eqToHom (Subtype.ext (composite_eq_of_hom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Comparison classification API: every equality of preserving idempotents recovers
one and only one actual fixed-source comparison. -/
def toIdempotentsFullyFaithful (S : C) : (toIdempotents S).FullyFaithful where
  preimage f := homOfCompositeEq (congrArg Subtype.val (Discrete.eq_of_hom f))
  map_preimage _ := Subsingleton.elim _ _
  preimage_map _ := Subsingleton.elim _ _

variable {E O : Type u} {A : UnarySystem E O}

/-- Theorem 9.8 API: include a fixed-source idempotent into the existing ambient category. -/
def ambientIdempotent (N : FixedSourceIdempotent A) :
    CommutingIdempotent (UnarySystem E O) := ⟨A, N.val, N.property⟩

/-- Chapter 9.3 inverse: the actual image system, image projection, and image inclusion
of the given preserving idempotent form a strictly fixed-source splitting. -/
def ofIdempotent (N : FixedSourceIdempotent A) : FixedSourceSplitting A :=
  ⟨(ambientIdempotent N).imageSystem, (ambientIdempotent N).imageProjection,
    (ambientIdempotent N).imageInclusion, (ambientIdempotent N).image_section_q⟩

/-- Image API normal form: splitting an idempotent and taking `sq` recovers it exactly. -/
@[simp] theorem ofIdempotent_idempotent (N : FixedSourceIdempotent A) :
    (ofIdempotent N).idempotent = N := by
  apply Subtype.ext
  rfl

/-- Chapter 9.3: fixed-source splittings are classified by the discrete groupoid of
preserving idempotents. The only existence input is constructed by taking the actual image. -/
theorem toIdempotents_isEquivalence (A : UnarySystem E O) :
    (toIdempotents A).IsEquivalence := by
  let ff := toIdempotentsFullyFaithful A
  refine { faithful := ff.faithful, full := ff.full, essSurj := ⟨?_⟩ }
  intro N
  exact ⟨ofIdempotent N.as, ⟨eqToIso (congrArg Discrete.mk (ofIdempotent_idempotent N.as))⟩⟩

/-- Chapter 9.3: the full fixed-source splitting groupoid is equivalent to the
preserving-idempotent discrete groupoid; its forward functor reads `N=sq`. -/
noncomputable def idempotentsEquivalence (A : UnarySystem E O) :
    FixedSourceSplitting A ≌ Discrete (FixedSourceIdempotent A) := by
  letI := toIdempotents_isEquivalence A
  exact (toIdempotents A).asEquivalence

end FixedSourceSplitting

end SHIGURE.QuotientsSymmetry
