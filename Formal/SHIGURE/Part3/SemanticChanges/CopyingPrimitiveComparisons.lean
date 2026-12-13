import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveModelMaps
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Core

/-! # Raw comparisons of primitive model changes

Construction 7.5 at a fixed scheme and actual interpretation. Objects retain
independently locally split models and arbitrary carrier sheaf morphisms. Comparisons consist of
endpoint model isomorphisms and the carrier sheaf square. The equivalence below
recovers every isomorphism in the actual comma category, without assuming an
equivalence or a commutative-square certificate in the raw object data.

## Implementation notes

The independent raw comparison is proved equivalent to every actual comma
isomorphism before using mathlib's induced category for its composition laws.
This reuses the existing set presentation's construction with native copying
models; the primitive map itself is allowed to be noninvertible.
-/

universe u

namespace SHIGURE.SemanticChanges.CopyingTheory

open AlgebraicGeometry CategoryTheory

variable {S T : Theory.{u}} {B₀ : Scheme.{u}}

/-- A primitive change with both independently chosen endpoint models. -/
structure PrimitiveChange (i : Interpretation S T) where
  /-- The independently chosen locally split source model. -/
  source : Models S B₀
  /-- The independently chosen locally split target model. -/
  target : Models T B₀
  /-- The raw sheaf carrier maps with translated primitive equations. -/
  comparison : PrimitiveModelMap i source target

/-- The actual comma object presented by the primitive carrier equations. -/
noncomputable def PrimitiveChange.toComma {i : Interpretation S T}
    (X : PrimitiveChange (B₀ := B₀) i) : Comma (𝟭 (Models S B₀)) (pullback i B₀) :=
  ⟨X.source, X.target, X.comparison.toModelHom⟩

/-- A raw comparison uses actual endpoint isomorphisms and the carrier square.
It imposes no invertibility on the primitive change itself. -/
structure PrimitiveComparison {i : Interpretation S T} (X Y : PrimitiveChange (B₀ := B₀) i) where
  /-- The actual source endpoint isomorphism. -/
  sourceIso : X.source ≅ Y.source
  /-- The actual target endpoint isomorphism. -/
  targetIso : X.target ≅ Y.target
  /-- The square of the original carrier sheaf morphisms at every sort. -/
  comm (s : S.signature.SortType) :
    sourceIso.hom.hom.onSort s ≫ Y.comparison.val s =
      X.comparison.val s ≫ targetIso.hom.hom.onSort (i.onSort s)

namespace PrimitiveComparison

variable {i : Interpretation S T} {X Y : PrimitiveChange (B₀ := B₀) i}

/-- Endpoint isomorphisms determine a raw comparison when its square holds. -/
@[ext] theorem ext {f g : PrimitiveComparison X Y}
    (hs : f.sourceIso = g.sourceIso) (ht : f.targetIso = g.targetIso) : f = g := by
  cases f
  cases g
  cases hs
  cases ht
  rfl

/-- The carrier sheaf square is exactly the native model square, on all sorts. -/
theorem comm_iff (a : X.source ≅ Y.source) (b : X.target ≅ Y.target) :
    (∀ s, a.hom.hom.onSort s ≫ Y.comparison.val s =
      X.comparison.val s ≫ b.hom.hom.onSort (i.onSort s)) ↔
    a.hom ≫ Y.comparison.toModelHom =
      X.comparison.toModelHom ≫ (pullback i B₀).map b.hom := by
  constructor
  · intro h
    apply ObjectProperty.hom_ext
    apply SheafStructure.Hom.ext
    funext s
    exact h s
  · intro h s
    exact congrArg (fun f => f.hom.onSort s) h

/-- Construct the entire actual comma isomorphism from the raw comparison. -/
noncomputable def toCommaIso (f : PrimitiveComparison X Y) : X.toComma ≅ Y.toComma :=
  Comma.isoMk f.sourceIso f.targetIso ((comm_iff _ _).1 f.comm)

/-- Recover the raw comparison from any actual comma isomorphism. -/
noncomputable def ofCommaIso (f : X.toComma ≅ Y.toComma) : PrimitiveComparison X Y where
  sourceIso := Comma.leftIso f
  targetIso := Comma.rightIso f
  comm := (comm_iff _ _).2 f.hom.w

/-- Both raw endpoint isomorphisms are preserved exactly. -/
@[simp] theorem ofCommaIso_toCommaIso (f : PrimitiveComparison X Y) :
    ofCommaIso f.toCommaIso = f := by
  apply ext <;> apply Iso.ext <;> rfl

/-- Every actual comparison, including its complete square, is recovered. -/
@[simp] theorem toCommaIso_ofCommaIso (f : X.toComma ≅ Y.toComma) :
    (ofCommaIso f).toCommaIso = f := by
  apply Iso.ext
  apply Comma.hom_ext <;> rfl

/-- Raw carrier sheaf comparisons present all actual comma isomorphisms. -/
noncomputable def commaIsoEquiv : PrimitiveComparison X Y ≃ (X.toComma ≅ Y.toComma) where
  toFun := toCommaIso
  invFun := ofCommaIso
  left_inv := ofCommaIso_toCommaIso
  right_inv := toCommaIso_ofCommaIso

end PrimitiveComparison

/-- Evaluate a raw primitive change in the actual comma core. -/
noncomputable def PrimitiveChange.toCore {i : Interpretation S T}
    (X : PrimitiveChange (B₀ := B₀) i) : Core (Comma (𝟭 (Models S B₀)) (pullback i B₀)) := ⟨X.toComma⟩

/-- All raw changes with every invertible endpoint comparison square. -/
abbrev PrimitiveComparisonGroupoid (i : Interpretation S T) (B₀ : Scheme.{u}) :=
  InducedCategory (Core (Comma (𝟭 (Models S B₀)) (pullback i B₀)))
    (PrimitiveChange.toCore (i := i) (B₀ := B₀))

namespace PrimitiveComparison

variable {i : Interpretation S T} {X Y : PrimitiveComparisonGroupoid i B₀}

/-- A raw comparison constructs an arrow in the whole comparison groupoid. -/
noncomputable def toHom (f : PrimitiveComparison X Y) : X ⟶ Y :=
  InducedCategory.homMk ⟨f.toCommaIso⟩

/-- Every groupoid arrow recovers the raw endpoint data and carrier sheaf square. -/
noncomputable def ofHom (f : X ⟶ Y) : PrimitiveComparison X Y :=
  ofCommaIso f.hom.iso

/-- Theorem 7.6 copying inverse law. Recovering the pair of endpoint isomorphisms from its comma
morphism verifies one direction on comparisons. -/
@[simp] theorem ofHom_toHom (f : PrimitiveComparison X Y) : ofHom f.toHom = f :=
  ofCommaIso_toCommaIso f

/-- No groupoid arrow is omitted by the raw comparison API. -/
@[simp] theorem toHom_ofHom (f : X ⟶ Y) : (ofHom f).toHom = f := by
  apply InducedCategory.hom_ext
  apply CoreHom.ext
  exact toCommaIso_ofCommaIso f.hom.iso

/-- The full groupoid Hom type is precisely all raw comparisons. -/
noncomputable def homEquiv : PrimitiveComparison X Y ≃ (X ⟶ Y) where
  toFun := toHom
  invFun := ofHom
  left_inv := ofHom_toHom
  right_inv := toHom_ofHom

/-- Reading the source of a raw groupoid arrow returns the original isomorphism. -/
@[simp] theorem toHom_source (f : PrimitiveComparison X Y) :
    Comma.leftIso f.toHom.hom.iso = f.sourceIso := by
  apply Iso.ext
  rfl

/-- Reading the target of a raw groupoid arrow returns the original isomorphism. -/
@[simp] theorem toHom_target (f : PrimitiveComparison X Y) :
    Comma.rightIso f.toHom.hom.iso = f.targetIso := by
  apply Iso.ext
  rfl

/-- Identity raw comparison, with identity endpoint isomorphisms. -/
noncomputable def refl (X : PrimitiveComparisonGroupoid i B₀) : PrimitiveComparison X X :=
  ofHom (𝟙 X)

/-- Reverse the raw comparison and both endpoint isomorphisms. -/
noncomputable def symm (f : PrimitiveComparison X Y) : PrimitiveComparison Y X :=
  ofHom (Groupoid.inv f.toHom)

/-- Compose the carrier sheaf square through the actual comparison groupoid. -/
noncomputable def trans {Z : PrimitiveComparisonGroupoid i B₀}
    (f : PrimitiveComparison X Y) (g : PrimitiveComparison Y Z) : PrimitiveComparison X Z :=
  ofHom (f.toHom ≫ g.toHom)

/-- Identity comparison has precisely the identity source action. -/
@[simp] theorem refl_sourceIso (X : PrimitiveComparisonGroupoid i B₀) :
    (refl X).sourceIso = Iso.refl X.source := by apply Iso.ext; rfl

/-- Identity comparison has precisely the identity target action. -/
@[simp] theorem refl_targetIso (X : PrimitiveComparisonGroupoid i B₀) :
    (refl X).targetIso = Iso.refl X.target := by apply Iso.ext; rfl

/-- Inverting a raw comparison inverts its source isomorphism. -/
@[simp] theorem symm_sourceIso (f : PrimitiveComparison X Y) :
    f.symm.sourceIso = f.sourceIso.symm := by apply Iso.ext; rfl

/-- Inverting a raw comparison inverts its target isomorphism. -/
@[simp] theorem symm_targetIso (f : PrimitiveComparison X Y) :
    f.symm.targetIso = f.targetIso.symm := by apply Iso.ext; rfl

/-- Raw composition retains the original composed source isomorphisms. -/
@[simp] theorem trans_sourceIso {Z : PrimitiveComparisonGroupoid i B₀}
    (f : PrimitiveComparison X Y) (g : PrimitiveComparison Y Z) :
    (f.trans g).sourceIso = f.sourceIso ≪≫ g.sourceIso := by apply Iso.ext; rfl

/-- Raw composition retains the original composed target isomorphisms. -/
@[simp] theorem trans_targetIso {Z : PrimitiveComparisonGroupoid i B₀}
    (f : PrimitiveComparison X Y) (g : PrimitiveComparison Y Z) :
    (f.trans g).targetIso = f.targetIso ≪≫ g.targetIso := by apply Iso.ext; rfl

end PrimitiveComparison

/-- Keep both endpoints and every endpoint isomorphism of a comparison. -/
noncomputable def primitiveEndpoints (i : Interpretation S T) (B₀ : Scheme.{u}) :
    PrimitiveComparisonGroupoid i B₀ ⥤ Core (Models S B₀) × Core (Models T B₀) where
  obj X := (⟨X.source⟩, ⟨X.target⟩)
  map f := (⟨Comma.leftIso f.hom.iso⟩, ⟨Comma.rightIso f.hom.iso⟩)
  map_id _ := rfl
  map_comp _ _ := rfl


end SHIGURE.SemanticChanges.CopyingTheory
