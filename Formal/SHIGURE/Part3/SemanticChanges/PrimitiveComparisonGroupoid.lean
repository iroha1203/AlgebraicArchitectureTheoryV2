import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisons
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Products.Basic

/-! # The groupoid of all raw primitive comparisons

The induced category reuses mathlib's composition and inverse laws. Its
public comparison API is the independently defined pointwise square, proved
equivalent to the full Hom type. No primitive change is required invertible.
-/

universe u

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {S T : Theory.{u}}

/-- Evaluate a raw primitive change in the actual comma core. -/
noncomputable def PrimitiveChange.toCore {u : Interpretation S T}
    (X : PrimitiveChange u) : Core (Comma (𝟭 (Model S)) u.pullback) := ⟨X.toComma⟩

/-- All raw changes with every invertible endpoint comparison square. -/
abbrev PrimitiveComparisonGroupoid (u : Interpretation S T) :=
  InducedCategory (Core (Comma (𝟭 (Model S)) u.pullback))
    (PrimitiveChange.toCore (u := u))

namespace PrimitiveComparison

variable {u : Interpretation S T} {X Y : PrimitiveComparisonGroupoid u}

/-- A raw comparison constructs an arrow in the whole comparison groupoid. -/
noncomputable def toHom (f : PrimitiveComparison X Y) : X ⟶ Y :=
  InducedCategory.homMk ⟨f.toCommaIso⟩

/-- Every groupoid arrow recovers the raw endpoint data and pointwise square. -/
noncomputable def ofHom (f : X ⟶ Y) : PrimitiveComparison X Y :=
  ofCommaIso f.hom.iso

/-- Theorem 7.6 Set inverse law. The comma isomorphism retains the entire endpoint pair needed to
reconstruct a raw comparison from a groupoid morphism. -/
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
noncomputable def refl (X : PrimitiveComparisonGroupoid u) : PrimitiveComparison X X :=
  ofHom (𝟙 X)

/-- Reverse the raw comparison and both endpoint isomorphisms. -/
noncomputable def symm (f : PrimitiveComparison X Y) : PrimitiveComparison Y X :=
  ofHom (Groupoid.inv f.toHom)

/-- Compose the pointwise square through the actual comparison groupoid. -/
noncomputable def trans {Z : PrimitiveComparisonGroupoid u}
    (f : PrimitiveComparison X Y) (g : PrimitiveComparison Y Z) : PrimitiveComparison X Z :=
  ofHom (f.toHom ≫ g.toHom)

/-- Identity comparison has precisely the identity source action. -/
@[simp] theorem refl_sourceIso (X : PrimitiveComparisonGroupoid u) :
    (refl X).sourceIso = Iso.refl X.source := by apply Iso.ext; rfl

/-- Identity comparison has precisely the identity target action. -/
@[simp] theorem refl_targetIso (X : PrimitiveComparisonGroupoid u) :
    (refl X).targetIso = Iso.refl X.target := by apply Iso.ext; rfl

/-- Inverting a raw comparison inverts its source isomorphism. -/
@[simp] theorem symm_sourceIso (f : PrimitiveComparison X Y) :
    f.symm.sourceIso = f.sourceIso.symm := by apply Iso.ext; rfl

/-- Inverting a raw comparison inverts its target isomorphism. -/
@[simp] theorem symm_targetIso (f : PrimitiveComparison X Y) :
    f.symm.targetIso = f.targetIso.symm := by apply Iso.ext; rfl

/-- Raw composition retains the original composed source isomorphisms. -/
@[simp] theorem trans_sourceIso {Z : PrimitiveComparisonGroupoid u}
    (f : PrimitiveComparison X Y) (g : PrimitiveComparison Y Z) :
    (f.trans g).sourceIso = f.sourceIso ≪≫ g.sourceIso := by apply Iso.ext; rfl

/-- Raw composition retains the original composed target isomorphisms. -/
@[simp] theorem trans_targetIso {Z : PrimitiveComparisonGroupoid u}
    (f : PrimitiveComparison X Y) (g : PrimitiveComparison Y Z) :
    (f.trans g).targetIso = f.targetIso ≪≫ g.targetIso := by apply Iso.ext; rfl

end PrimitiveComparison

/-- Keep both endpoints and every endpoint isomorphism of a comparison. -/
noncomputable def primitiveEndpoints (u : Interpretation S T) :
    PrimitiveComparisonGroupoid u ⥤ Core (Model S) × Core (Model T) where
  obj X := (⟨X.source⟩, ⟨X.target⟩)
  map f := (⟨Comma.leftIso f.hom.iso⟩, ⟨Comma.rightIso f.hom.iso⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

end SHIGURE.SemanticChanges
