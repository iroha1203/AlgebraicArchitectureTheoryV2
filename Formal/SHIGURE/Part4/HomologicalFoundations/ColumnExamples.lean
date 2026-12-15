import Formal.SHIGURE.Part4.HomologicalFoundations.ColumnEdges
import Formal.SHIGURE.Part4.HomologicalFoundations.ColumnFunctor
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeZero

/-! # Both orientations of the column criterion on the C.1 sequence -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

open Grid
/-- The projection used on the left has a lift in every degree. -/
theorem lowerProjection_surjective (n : ℕ) :
    Function.Surjective ((lowerProjection f).f n) := by
  exact augment_surjective (K := (alternating A).obj (resolution f ⋙ Tower.lower A))
    (C := lowerAxis f) (fun _ => LinearMap.id) (fun _ _ => rfl)
    (fun i x => axis_exact _ (lower_parallel f) i |>.apply_apply_eq_zero x)
    (fun _ => Function.surjective_id) n

/-- The projection used on the right also has a lift in every degree. -/
theorem relativeProjection_surjective (n : ℕ) :
    Function.Surjective ((relativeProjection f).f n) :=
  rowAugment_surjective (K := relativeGrid f) (C := relativeTarget f)
    (relativeEdge f) (relativeEdge_v f) (fun j => (relative_zero f j).apply_apply_eq_zero)
    (relative_surjective f) n

/-- A constant family of the actual left projections gives a quasi-isomorphism
on totals even though its columns fail injectivity in every positive degree. -/
theorem lower_constant_comparison [Nontrivial A] :
    QuasiIso ((assemble A).map ((Functor.const SimplexCategoryᵒᵖ).map (lowerProjection f))) ∧
      ∀ n : ℕ, ¬ Function.Injective ((lowerProjection f).f (n+1)) :=
  ⟨assemble_quasiIso _ (fun _ => lowerProjection_surjective f)
    (fun _ => lowerProjection_quasiIso f), lowerProjection_not_injective f⟩

/-- The right projection in the other orientation is also noninjective
in each positive degree, while the map on totals of the constant family
is a quasi-isomorphism. -/
theorem relative_constant_comparison [Nontrivial A] :
    QuasiIso ((assemble A).map ((Functor.const SimplexCategoryᵒᵖ).map (relativeProjection f))) ∧
      ∀ n : ℕ, ¬ Function.Injective ((relativeProjection f).f (n+1)) := by
  refine ⟨assemble_quasiIso _ (fun _ => relativeProjection_surjective f)
    (fun _ => relativeProjection_quasiIso f), ?_⟩
  intro n
  haveI : Nontrivial ((relativeGrid f).cell (n+1) 0) := by
    let e := relativeRepr f (n+1) 0
    letI : Nonempty (Prism.labels f 0 (n+1)) := ⟨(0 : A)⟩
    exact e.symm.injective.nontrivial
  exact rowAugment_not_injective (K := relativeGrid f) (C := relativeTarget f)
    (relativeEdge f) (relativeEdge_v f) (fun j => (relative_zero f j).apply_apply_eq_zero) n

end SHIGURE.Transitivity
