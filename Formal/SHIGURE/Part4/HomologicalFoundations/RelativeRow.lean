import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeHoriz
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseRow
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinRows
import Formal.SHIGURE.Part4.HomologicalFoundations.GridResolution

/-! # Coordinates of horizontal faces on the relative term (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

open Grid
/-- The relative term of the double complex of the transitivity triangle. -/
abbrev relativeGrid : Grid A := (alternating A).obj (resolution f ⋙ Tower.relative A)

/-- Coordinates identify every horizontal map with the linearized map on labels. -/
theorem relative_coordinates {i l : ℕ} (u : Fin l →o Fin i) (j : ℕ)
    (z : (Tower.relative A).obj (pair f i (j+1))) :
    (relativeBasis f l j).repr (onRelative f u j z) =
      Prism.push A (horizontal f u j) ((relativeBasis f i j).repr z) := by
  suffices he : (relativeBasis f l j).repr.toLinearMap ∘ₗ (onRelative f u j).hom =
      Prism.push A (horizontal f u j) ∘ₗ (relativeBasis f i j).repr.toLinearMap from
    LinearMap.congr_fun he z
  apply (relativeBasis f i j).ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    onRelative_basis, Module.Basis.repr_self, Prism.push_single]

/-- The basis comparison as a module isomorphism. -/
def coordinatesIso (i j : ℕ) :
    (Tower.relative A).obj (pair f i (j+1)) ≅ ModuleCat.of A (stage (target f i) j →₀ A) :=
  (relativeBasis f i j).repr.toModuleIso

/-- Coordinates are natural on all horizontal operators. -/
theorem coordinates_natural {i l : ℕ} (u : Fin l →o Fin i) (j : ℕ) :
    onRelative f u j ≫ (coordinatesIso f l j).hom =
      (coordinatesIso f i j).hom ≫ ModuleCat.ofHom (Prism.push A (horizontal f u j)) := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext (relative_coordinates f u j)

/-- Assemble a row comparison before specializing the tower functor. -/
def assembleRow (j : ℕ) (L : Tower A ⥤ ModuleCat.{u} A)
    (e : ∀ i, L.obj (pair f i (j+1)) ≅ ModuleCat.of A (stage (target f i) j →₀ A))
    (h : ∀ {i l} (u : Fin l →o Fin i),
      L.map (pairMap f u (OrderHom.id : Fin (j+1) →o _)) ≫ (e l).hom =
        (e i).hom ≫ ModuleCat.ofHom (Prism.push A (horizontal f u j))) :
    Grid.row (resolution f ⋙ L) j ≅ Prism.labelModule f j :=
  NatIso.ofComponents (fun i => e (i.unop.len+1))
    (fun g => h g.unop.toOrderHom)

/-- The relative simplicial row is the free simplicial module on the labels. -/
def relativeRowIso (j : ℕ) :
    Grid.row (resolution f ⋙ Tower.relative A) j ≅ Prism.labelModule f j :=
  assembleRow f j (Tower.relative A) (fun i => coordinatesIso f i j)
    (fun u => coordinates_natural f u j)

/-- Pass to chain complexes via the alternating functor. -/
def relativeChainIso (j : ℕ) : (relativeGrid f).flip.X j ≅
    (AlgebraicTopology.alternatingFaceMapComplex _).obj (Prism.labelModule f j) :=
  Grid.rowIso _ _ ≪≫
    (AlgebraicTopology.alternatingFaceMapComplex _).mapIso (relativeRowIso f j)

end SHIGURE.Transitivity
