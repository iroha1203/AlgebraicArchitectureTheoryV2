import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeAxis
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeTransport
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyAugment

/-! # Exactness at the augmented column of relative forms (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

open AlgebraicTopology Grid

/-- The alternating complex of the relative forms at the augmented column. -/
abbrev relativeTarget : ChainComplex (ModuleCat.{u} A) ℕ :=
  (alternatingFaceMapComplex _).obj (axisTower f ⋙ Tower.relative A)

/-- Differential basis on the augmented column. -/
def relativeTargetRepr (j : ℕ) :
    (relativeTarget f).X j ≃ₗ[A] (stage (target f 0) j →₀ A) :=
  (coordinatesIso f 0 j).toLinearEquiv

/-- Reading the comparison at horizontal degree zero retains the
given naturality square at the empty ordinal. -/
private theorem assemble_aug (j : ℕ) (L : Tower A ⥤ ModuleCat.{u} A)
    (e : ∀ i, L.obj (pair f i (j+1)) ≅ ModuleCat.of A (stage (target f i) j →₀ A))
    (h : ∀ {i l} (u : Fin l →o Fin i),
      L.map (pairMap f u (OrderHom.id : Fin (j+1) →o _)) ≫ (e l).hom =
        (e i).hom ≫ ModuleCat.ofHom (Prism.push A (horizontal f u j))) :
    let E := Grid.rowIso (resolution f ⋙ L) j ≪≫
      (alternatingFaceMapComplex _).mapIso (assembleRow f j L e h)
    (axisChainMap f L).f j ≫ (e 0).hom =
      E.hom.f 0 ≫ ModuleCat.ofHom (Prism.push A (Prism.labelAug f j 0)) := by
  exact h (empty 1)

/-- The horizontal augmentation also acts by linearizing the label map. -/
theorem relative_aug (j : ℕ) :
    Prism.push A (Prism.labelAug f j 0) ∘ₗ (relativeRepr f 0 j).toLinearMap =
      (relativeTargetRepr f j).toLinearMap ∘ₗ relativeEdge f j := by
  have he := assemble_aug f j (Tower.relative A) (fun i => coordinatesIso f i j)
    (fun u => coordinates_natural f u j)
  exact congrArg ModuleCat.Hom.hom he.symm

/-- Exactness at horizontal degree zero. -/
theorem relative_zero (j : ℕ) :
    Function.Exact ((relativeGrid f).h 0 j) (relativeEdge f j) :=
  (Function.Exact.iff_of_ladder_linearEquiv (relative_horizontal f 0 j)
    (relative_aug f j)).mp (Prism.row_exact_zero f j)

/-- Surjectivity onto the forms of the augmented column. -/
theorem relative_surjective (j : ℕ) : Function.Surjective (relativeEdge f j) := by
  intro x
  obtain ⟨z, hz⟩ := Prism.row_surjective f j (relativeTargetRepr f j x)
  obtain ⟨y, rfl⟩ := (relativeRepr f 0 j).surjective z
  exact ⟨y, (relativeTargetRepr f j).injective
    ((LinearMap.congr_fun (relative_aug f j) y).symm.trans hz)⟩

/-- The third total complex projects onto the augmented column. -/
def relativeProjection : (totalSequence f).X₃ ⟶ relativeTarget f :=
  rowAugment (K := relativeGrid f) (relativeEdge f) (relativeEdge_v f)
    (fun j => (relative_zero f j).apply_apply_eq_zero)

/-- The projection reads the vertical axis with positive sign. -/
theorem relativeProjection_apply (n : ℕ) (x : (relativeGrid f).diagonal n) :
    (relativeProjection f).f n x = relativeEdge f n (x.val 0 n) :=
  rowAugment_apply (K := relativeGrid f) (C := relativeTarget f) (relativeEdge f)
    (relativeEdge_v f) (fun j => (relative_zero f j).apply_apply_eq_zero) n x

/-- The projection of the relative term is a quasi-isomorphism. -/
theorem relativeProjection_quasiIso : QuasiIso (relativeProjection f) :=
  quasiIso_rowAugment (K := relativeGrid f) (C := relativeTarget f)
    (relativeEdge f) (relativeEdge_v f) (relative_surjective f) (relative_zero f)
    (relative_positive f)

end SHIGURE.Transitivity
