import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialMaps
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingFunctor
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationPullback

/-! # Reconstruction of the locally free polynomial model category

## Implementation notes

Take each rank-labelled model and literally read its primitive tables.
On Hom use the two proved object equalities and the inverse given by
the comparison tables. Theorem 22.2a(3) gives both inverse functor equalities
even though the section and test observations may have a larger universe
than the sheaf maps. We also record the identification before
forgetting any of the testwise Part 1 model arrows.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations

noncomputable section

variable (X : Scheme.{u}) (T : Theory.{u})
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Assembly is fully faithful via the comparison inverse at the two actual endpoints. -/
def fullyFaithful : (assembly X T).FullyFaithful where
  preimage := Hom.read
  map_preimage := Hom.assemble_read
  preimage_map := Hom.read_assemble

/-- Reading uses the prescribed primitive tables and every original comparison. -/
def reading : LocallyFreePolynomialModels X T ⥤ ModelTable X T :=
  ReadingFunctor.reading (fullyFaithful X T) read assemble_read

/-- Assembly in Part 3 after reading is strictly the identity on models and all arrows. -/
theorem reading_assembly : reading X T ⋙ assembly X T = 𝟭 (LocallyFreePolynomialModels X T) :=
  ReadingFunctor.reading_assembly (fullyFaithful X T) read assemble_read

/-- Reading restores all local observations on objects and comparisons. -/
theorem assembly_reading : assembly X T ⋙ reading X T = 𝟭 (ModelTable X T) :=
  ReadingFunctor.assembly_reading (fullyFaithful X T) read assemble_read read_assemble

/-- Theorem 22.2a(3). Locally free polynomial models with all their module comparisons. -/
def equivalence : LocallyFreePolynomialModels X T ≌ ModelTable X T :=
  CategoryTheory.Equivalence.mk (reading X T) (assembly X T)
    (eqToIso (reading_assembly X T).symm) (eqToIso (assembly_reading X T))

/-- Test evaluation recovers the entire original model functor, including its maps. -/
theorem evaluation (Y : Scheme.{u}) (g : Y ⟶ X) :
    reading X T ⋙ assembly X T ⋙ LocallyFreePolynomialModels.evaluate Y g =
      LocallyFreePolynomialModels.evaluate Y g := by
  rw [← Functor.assoc, reading_assembly, Functor.id_comp]

variable {X T}

/-- Reading a linear comparison leaves its actual module maps intact. -/
theorem reading_onSort {A B : LocallyFreePolynomialModels X T} (H : A ⟶ B)
    (s : T.signature.SortType) :
    (Hom.assemble ((reading X T).map H)).onSort s = H.onSort s := by
  have e := ReadingFunctor.map (fullyFaithful X T) read assemble_read H
  change ((assembly X T).map ((reading X T).map H)).onSort s = _
  unfold reading
  rw [e, LocallyFreePolynomialModels.comp_onSort, LocallyFreePolynomialModels.comp_onSort,
    LocallyFreePolynomialModels.eqToHom_onSort, LocallyFreePolynomialModels.eqToHom_onSort]
  change 𝟙 _ ≫ H.onSort s ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- The full comparison graph of a read arrow is obtained by direct section and point readings. -/
theorem reading_maps {A B : LocallyFreePolynomialModels X T} (H : A ⟶ B)
    (s : T.signature.SortType) :
    (Hom.maps ((reading X T).map H) s) = Comparison.read (H.onSort s) := by
  apply Comparison.ext
  rw [Comparison.assemble_read]
  exact reading_onSort H s

/-- The singleton graph on every test is the actual Part 1 action of the original map. -/
theorem reading_point {A B : LocallyFreePolynomialModels X T} (H : A ⟶ B)
    (Y : Scheme.{u}) (g : Y ⟶ X) (s : T.signature.SortType) (x : ModulePoint (A.str.carrier s) g) :
    (Hom.maps ((reading X T).map H) s).points.app Y g x =
      (H.toNativeModelHom Y g).hom.onSort s x := by
  rw [reading_maps]
  exact Graph.app_read (SheafNaturalMap.ofModuleHom (H.onSort s)) Y g x

end

end SHIGURE.Reconstruction.SheafPolynomial.ModelTable
