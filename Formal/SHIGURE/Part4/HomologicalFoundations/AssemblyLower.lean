import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyCollapse
import Formal.SHIGURE.Part4.HomologicalFoundations.GridResolution

/-! # The horizontal complex for the first term of transitivity (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory Opposite Simplicial Grid
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- Lower differentials only use the first map of the tower. In the vertical
direction the first algebra stays fixed, even as the second one varies. -/
theorem lower_parallel (i : ℕ) {a b : SimplexCategoryᵒᵖ} (u v : a ⟶ b) :
    ((Functor.curry.obj (resolution f ⋙ Tower.lower A)).obj (op ⦋i⦌)).map u =
      ((Functor.curry.obj (resolution f ⋙ Tower.lower A)).obj (op ⦋i⦌)).map v := rfl

/-- The horizontal chain complex of the lower forms with coefficients in A. -/
abbrev lowerAxis : ChainComplex (ModuleCat.{u} A) ℕ :=
  ((alternating A).obj (resolution f ⋙ Tower.lower A)).flip.X 0

/-- Projection from the first term of the short exact sequence to the
complex of lower forms. -/
def lowerProjection : (totalSequence f).X₁ ⟶ lowerAxis f :=
  collapse _ (lower_parallel f)

/-- The vertical resolution adds no homology to the first term of the
short exact sequence for any composition k → B → A. -/
theorem lowerProjection_quasiIso : QuasiIso (lowerProjection f) :=
  collapse_quasiIso _ (lower_parallel f)

end SHIGURE.Transitivity
