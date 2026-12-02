import Formal.SHIGURE.Part3.SemanticChanges.NativeTranslationPrograms

/-!
# Models equipped with a reference for their common primitive reduct

The semantic category uses only arrows preserving the chosen reference.
The reduct functor and the reference object are model-level data. The
identifications between two reducts and their naturality are derived.
-/

open CategoryTheory

universe u v w z

namespace SHIGURE.SemanticChanges

variable {E : Type u} [Category.{v} E] {K : Type w} [Category.{z} K]

/-- An endpoint together with the specified identification of its whole reduct. -/
structure ReferencedPrimitiveModel (red : E ⥤ K) (M : K) where
  endpoint : E
  reference : red.obj endpoint ≅ M

namespace ReferencedPrimitiveModel

variable {red : E ⥤ K} {M : K}

/-- An admitted map respects the identification with the one common object. -/
def Fixes (A B : ReferencedPrimitiveModel red M) (f : A.endpoint ⟶ B.endpoint) : Prop :=
  red.map f ≫ B.reference.hom = A.reference.hom

/-- The actual semantic category of referenced endpoints. -/
instance : Category.{v} (ReferencedPrimitiveModel red M) where
  Hom A B := {f : A.endpoint ⟶ B.endpoint // Fixes A B f}
  id A := ⟨𝟙 A.endpoint, by simp [Fixes]⟩
  comp f g := ⟨f.val ≫ g.val, by
    unfold Fixes
    rw [Functor.map_comp, Category.assoc, g.property]
    exact f.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- Forget the reference while keeping the actual underlying model map. -/
def forget (red : E ⥤ K) (M : K) : ReferencedPrimitiveModel red M ⥤ E where
  obj A := A.endpoint
  map f := f.val

variable {E' : Type*} [Category* E'] {red' : E' ⥤ K}

/-- Both independent endpoints identify their full reduct with the same object. -/
def identify (A : ReferencedPrimitiveModel red M) (B : ReferencedPrimitiveModel red' M) :
    red.obj A.endpoint ≅ red'.obj B.endpoint :=
  A.reference ≪≫ B.reference.symm

/-- Composing a retained map with the reference comparison is independent of
which endpoint was identified first. -/
theorem identify_naturality {A A' : ReferencedPrimitiveModel red M}
    {B B' : ReferencedPrimitiveModel red' M} (f : A ⟶ A') (g : B ⟶ B') :
    red.map f.val ≫ (identify A' B').hom = (identify A B).hom ≫ red'.map g.val := by
  apply (cancel_mono B'.reference.hom).mp
  have hg : red'.map g.val ≫ B'.reference.hom = B.reference.hom := g.property
  simp only [identify, Iso.trans_hom, Iso.symm_hom, Category.assoc, hg,
    Iso.inv_hom_id, Category.comp_id]
  exact f.property

/-- Model-level commuting reducts lift theory pullback to the actual referenced
categories. The supplied comparison is a natural isomorphism of reduct functors. -/
def lift (P : E' ⥤ E) (c : P ⋙ red ≅ red') (M : K) :
    ReferencedPrimitiveModel red' M ⥤ ReferencedPrimitiveModel red M where
  obj B := ⟨P.obj B.endpoint, c.app B.endpoint ≪≫ B.reference⟩
  map {A B} f := ⟨P.map f.val, by
    change red.map (P.map f.val) ≫ c.hom.app B.endpoint ≫ B.reference.hom =
      c.hom.app A.endpoint ≫ A.reference.hom
    rw [← Category.assoc, ← Functor.comp_map, c.hom.naturality, Category.assoc, f.property]⟩
  map_id A := Subtype.ext (P.map_id A.endpoint)
  map_comp f g := Subtype.ext (P.map_comp f.val g.val)

/-- A native interpretation supplies an actual reduct, computed on models
and arrows by Part I. Named inclusions are a special case. -/
noncomputable abbrev nativeReduct {T S : Theory.{u}} (i : Interpretation S T) :=
  NativeCartesian.pullback i

/-- With the identity reduct, independent reference coordinates are allowed. -/
def withCoordinates {X Y : K} (e : X ≅ Y) : ReferencedPrimitiveModel (𝟭 K) Y :=
  ⟨X, e⟩

/-- Reference coordinates can change by a nonidentity isomorphism. -/
theorem coordinate_change {X Y : K} (e : X ≅ Y) :
    identify (withCoordinates e) (withCoordinates (Iso.refl Y)) = e := by
  ext
  simp [identify, withCoordinates]

end ReferencedPrimitiveModel

end SHIGURE.SemanticChanges
