import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalAffineIdentification
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalModuleMarkOverlaps

/-!
# Matrix coordinates for the same two module descent transitions

## Implementation notes

Compare the two routes on the literal pairwise overlap in the supplied frames. Injectivity
of the framed matrix equivalence proves that the matrix condition is exactly the sheaf-map
square. Giving a condition on a new independently chosen coefficient algebra would require
transporting the overlap and its frames first.
-/

universe u v

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies

variable {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (A B : FppfModuleDescentData cover) (mark : ∀ i, (A.obj i).obj ⟶ (B.obj i).obj)
  {m n : ℕ}
  (sourceLeft : ∀ i j : cover.I₀, Marked.freeModuleSheaf (pullback (cover.f i) (cover.f j)) m ≅
    (Scheme.Modules.pullback (pullback.fst (cover.f i) (cover.f j))).obj (A.obj i).obj)
  (sourceRight : ∀ i j : cover.I₀, Marked.freeModuleSheaf (pullback (cover.f i) (cover.f j)) m ≅
    (Scheme.Modules.pullback (pullback.snd (cover.f i) (cover.f j))).obj (A.obj j).obj)
  (targetLeft : ∀ i j : cover.I₀, Marked.freeModuleSheaf (pullback (cover.f i) (cover.f j)) n ≅
    (Scheme.Modules.pullback (pullback.fst (cover.f i) (cover.f j))).obj (B.obj i).obj)
  (targetRight : ∀ i j : cover.I₀, Marked.freeModuleSheaf (pullback (cover.f i) (cover.f j)) n ≅
    (Scheme.Modules.pullback (pullback.snd (cover.f i) (cover.f j))).obj (B.obj j).obj)

/-- The matrices of the two native transitions and the two mark maps on each
actual overlap, in their four given pulled frames. -/
def PolynomialModuleMarksMatrixPairwise : Prop :=
  ∀ i j : cover.I₀,
    let p := pullback.fst (cover.f i) (cover.f j)
    let r := pullback.snd (cover.f i) (cover.f j)
    let q := p ≫ cover.f i
    let hr : r ≫ cover.f j = q := pullback.condition.symm
    freeChartLinearMapMatrixEquiv (targetLeft i j) (targetRight i j) (B.hom q p r rfl hr).hom *
        freeChartLinearMapMatrixEquiv (sourceLeft i j) (targetLeft i j) ((Scheme.Modules.pullback p).map (mark i)) =
      freeChartLinearMapMatrixEquiv (sourceRight i j) (targetRight i j) ((Scheme.Modules.pullback r).map (mark j)) *
        freeChartLinearMapMatrixEquiv (sourceLeft i j) (sourceRight i j) (A.hom q p r rfl hr).hom

/-- Matrix equality is exactly the same native square on every overlap. -/
theorem polynomialModuleMarksMatrixPairwise_iff :
    PolynomialModuleMarksMatrixPairwise cover A B mark sourceLeft sourceRight targetLeft targetRight ↔
      PolynomialModuleMarksPairwise cover A B mark :=
  forall_congr' (fun i => forall_congr' (fun j =>
    let p := pullback.fst (cover.f i) (cover.f j)
    let r := pullback.snd (cover.f i) (cover.f j)
    let q := p ≫ cover.f i
    let hr : r ≫ cover.f j = q := pullback.condition.symm
    framed_matrix_square_iff (sourceLeft i j) (sourceRight i j) (targetLeft i j) (targetRight i j)
      ((Scheme.Modules.pullback p).map (mark i)) ((Scheme.Modules.pullback r).map (mark j))
      (A.hom q p r rfl hr).hom (B.hom q p r rfl hr).hom))

end SHIGURE.PolynomialRealizations
