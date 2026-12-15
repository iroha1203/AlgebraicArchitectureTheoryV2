import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Change of polynomial presentation in the derived category (Lemma C.1)

Implementation notes. Extending along `n ↦ -n` transports both the differential
of (C.1) and the homotopy given by the difference of two lifts. This avoids
reconstructing that homotopy on integer indices. Polynomial presentations
supply lifts in both directions. Independence of the lift makes the resulting
isomorphism compatible with every further change of presentation.
-/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory Algebra

universe u w
variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- Place the relations and differentials of (C.1) in degrees −1 and 0
for localization in the derived category of A-modules. -/
abbrev cochain (P : Extension.{u} k A) : CochainComplex (ModuleCat.{u} A) ℤ :=
  (complex P).extend ComplexShape.embeddingDownNat

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] {P Q R : Extension.{u} k A}

/-- Localize the map of (C.1) induced by a lift over A. -/
def derivedMap (f : P.Hom Q) :
    DerivedCategory.Q.obj (cochain P) ⟶ DerivedCategory.Q.obj (cochain Q) :=
  DerivedCategory.Q.map (HomologicalComplex.extendMap (map f) ComplexShape.embeddingDownNat)

/-- The identity lift gives the unit for comparison in Lemma C.1. -/
theorem derivedMap_id (P : Extension.{u} k A) :
    derivedMap (.id P) = 𝟙 (DerivedCategory.Q.obj (cochain P)) := by
  unfold derivedMap
  rw [map_id, HomologicalComplex.extendMap_id, CategoryTheory.Functor.map_id]

/-- Compose lifts before or after localizing the comparison maps of Lemma C.1. -/
theorem derivedMap_comp (f : P.Hom Q) (g : Q.Hom R) :
    derivedMap (g.comp f) = derivedMap f ≫ derivedMap g := by
  unfold derivedMap
  rw [map_comp, HomologicalComplex.extendMap_comp, CategoryTheory.Functor.map_comp]

/-- The homotopy of Lemma C.1 makes the comparison independent of the lift. -/
theorem derivedMap_eq (f g : P.Hom Q) : derivedMap f = derivedMap g :=
  DerivedCategory.Q_map_eq_of_homotopy _ ((homotopy f g).extend ComplexShape.embeddingDownNat)

variable {ι κ μ : Type u} (S : Generators k A ι) (T : Generators k A κ)

/-- The two choices of generator lifts in Lemma C.1 induce mutually inverse
maps of the conormal complexes in the derived category. -/
def derivedChange :
    DerivedCategory.Q.obj (cochain S.toExtension) ≅
      DerivedCategory.Q.obj (cochain T.toExtension) where
  hom := derivedMap (Generators.defaultHom S T).toExtensionHom
  inv := derivedMap (Generators.defaultHom T S).toExtensionHom
  hom_inv_id := by rw [← derivedMap_comp, ← derivedMap_id]; exact derivedMap_eq _ _
  inv_hom_id := by rw [← derivedMap_comp, ← derivedMap_id]; exact derivedMap_eq _ _

/-- Any further lift between polynomial presentations gives the same
comparison of (C.1) as the direct change from S to U. -/
theorem derivedChange_natural (U : Generators k A μ) (f : T.toExtension.Hom U.toExtension) :
    (derivedChange S T).hom ≫ derivedMap f = (derivedChange S U).hom := by
  change derivedMap (Generators.defaultHom S T).toExtensionHom ≫ derivedMap f =
    derivedMap (Generators.defaultHom S U).toExtensionHom
  rw [← derivedMap_comp]
  exact derivedMap_eq _ _

end SHIGURE.Conormal
