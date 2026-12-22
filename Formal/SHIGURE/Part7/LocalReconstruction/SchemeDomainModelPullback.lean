import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainComparison
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainLaws

/-! # Flat coefficient changes for the simultaneous Law tests

## Implementation notes

Flatness enters through the inclusion of each domain in its input tensor.
The equations use the original test-scheme theorem. Each inclusion is
preserved by changing the factorization supplied by Part 4. Transferring
along the assembly comparison then gives the tests on the changed tables.
All the comparison maps are actual morphisms of the full subcategories.
-/

noncomputable section
universe u w

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SHIGURE.TensorDomains (expanded)

variable {X Y Z : Scheme.{u}} {k : Type u} [CommRing k] {σ : Signature.{u}} {I : Type w}
  (P : AffineLawPresentation k (expanded σ)) (L : I → DomainLaws.Clause σ)
  (b : X ⟶ Spec (CommRingCat.of k))

/-- A flat change takes every native model to a model of the same Laws. -/
theorem laws_pullback (f : Y ⟶ X) [Flat f] (A : Realizations P L b) :
    DomainLaws.laws P L (f ≫ b) ((DomainCover.pull σ f).obj A.obj) :=
  ⟨SatisfiesSchemeLaws.pullback (P := P) (A := A.obj.obj) A.property.1 f,
    fun j => DomainLaws.holds_pullback f A.obj (L j) (A.property.2 j)⟩

/-- Restrict the native flat change of Part 4 to the simultaneous Laws. -/
def realizationPullback (f : Y ⟶ X) [Flat f] : Realizations P L b ⥤ Realizations P L (f ≫ b) where
  obj A := ⟨(DomainCover.pull σ f).obj A.obj, laws_pullback P L b f A⟩
  map m := ObjectProperty.homMk ((DomainCover.pull σ f).map m.hom)
  map_id A := ObjectProperty.hom_ext _ ((DomainCover.pull σ f).map_id A.obj)
  map_comp m p := ObjectProperty.hom_ext _ ((DomainCover.pull σ f).map_comp m.hom p.hom)

/-- Pullback of all section graphs preserves the tests, with the coefficient
map composed on the correct side. -/
theorem conditions_pullback (f : Y ⟶ X) [Flat f] (A : Models P L b) :
    conditions P L (f ≫ b) ((pullback f).obj A.obj) :=
  (conditions_iff P L (f ≫ b) _).mpr (DomainLaws.laws_of_iso P L (f ≫ b)
    ((pullComparison f).app A.obj).symm (laws_pullback P L b f ((modelAssembly P L b).obj A)))

/-- The flat change on local diagrams satisfying the prescribed Laws. -/
def modelPullback (f : Y ⟶ X) [Flat f] : Models P L b ⥤ Models P L (f ≫ b) where
  obj A := ⟨(pullback f).obj A.obj, conditions_pullback P L b f A⟩
  map m := ObjectProperty.homMk ((pullback f).map m.hom)
  map_id A := ObjectProperty.hom_ext _ ((pullback f).map_id A.obj)
  map_comp m p := ObjectProperty.hom_ext _ ((pullback f).map_comp m.hom p.hom)

/-- The assembled change of coefficients is naturally isomorphic to the
original change on presheaf sections and their gluing data. -/
def modelComparison (f : Y ⟶ X) [Flat f] :
    modelPullback P L b f ⋙ modelAssembly P L (f ≫ b) ≅
      modelAssembly P L b ⋙ realizationPullback P L b f :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ ((pullComparison f).app A.obj))
    (fun m => ObjectProperty.hom_ext _ ((pullComparison f).hom.naturality m.hom))

/-- Equal structure maps change only the test certificate on the table. -/
def modelRebase {a c : X ⟶ Spec (CommRingCat.of k)} (h : a = c) : Models P L a ⥤ Models P L c where
  obj M := ⟨M.obj, h ▸ M.property⟩
  map m := ObjectProperty.homMk m.hom
  map_id _ := ObjectProperty.hom_ext _ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ rfl

/-- Identity constraint with the identity of the base scheme removed. -/
def modelUnit :
    modelPullback P L b (𝟙 X) ⋙ modelRebase P L (Category.id_comp b) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ ((unit X σ).app A.obj))
    (fun m => ObjectProperty.hom_ext _ ((unit X σ).hom.naturality m.hom))

/-- The comparison transforms the base by associativity before changing
the double pullback into the direct one. -/
def modelComp (f : Z ⟶ Y) (g : Y ⟶ X) [Flat f] [Flat g] :
    modelPullback P L b g ⋙ modelPullback P L (g ≫ b) f ⋙
      modelRebase P L (Category.assoc f g b).symm ≅ modelPullback P L b (f ≫ g) :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ ((composite f g).app A.obj))
    (fun m => ObjectProperty.hom_ext _ ((composite f g).hom.naturality m.hom))

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
