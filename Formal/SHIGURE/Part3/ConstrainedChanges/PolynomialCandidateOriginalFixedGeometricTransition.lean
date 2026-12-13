import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedFrameComposition

/-! # The actual geometric overlap on fixed sorts -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open RealizationFamilies PolynomialCandidatePointOverlap

/-- Cancel the identity in a framed transition to compute the overlap on a fixed sort in Proposition
7.9. -/
private theorem transition_through_unit {C : Type*} [Category* C]
    {F A B : C} (a : F ≅ A) (b : F ≅ B) (H : A ⟶ B) (g : F ⟶ F)
    (read : H = a.inv ≫ g ≫ b.hom) (unit : g = 𝟙 F) : H = a.inv ≫ b.hom := by
  rw [read, unit, Category.id_comp]

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (f : P.FixedBlock)

local notation "w" => P.fixedVertex f

/-- On a fixed sort, the actual geometric overlap becomes the identity in the
two pulled frames because the original cross-chart GL preserves that sort. -/
theorem fixedGeometricCarrierTransition
    (r l : cover.I₀) (s : (P.fixedSignature f).SortType) :
    let t := (P.fixedNames f).val.onSort s
    (D.overlap r l w).hom.onSort t =
      (pullFreeFrame (pullback.fst (cover.f r) (cover.f l)) (D.frame r w t)).inv ≫
      (pullFreeFrame (pullback.snd (cover.f r) (cover.f l)) (D.frame l w t)).hom := by
  letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  letI : Algebra k Γ(cover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  letI := SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover l)
  letI : Algebra k Γ(cover.X l, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover l)
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f l), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  let U := pullback (cover.f r) (cover.f l)
  let u := pullback.fst (cover.f r) (cover.f l)
  let v := pullback.snd (cover.f r) (cover.f l)
  let t := (P.fixedNames f).val.onSort s
  let K := (D.comparison r l).matrices w
  have Kone : K t = 1 := D.fixedOverlapBasis_one f r l s
  let A : U.Modules := (Scheme.Modules.pullback u).obj ((D.model r w).str.carrier t)
  let B : U.Modules := (Scheme.Modules.pullback v).obj ((D.model l w).str.carrier t)
  let F := Marked.freeModuleSheaf U (P.rank w t)
  let left : F ≅ A :=
    canonicalPulledFrame (P.rank w) (D.model r w).str.carrier (D.frame r w) u t
  let right : F ≅ B :=
    canonicalPulledFrame (P.rank w) (D.model l w).str.carrier (D.frame l w) v t
  let H : A ⟶ B := (D.overlap r l w).hom.onSort t
  let freeArrow : F ⟶ F := (polynomialBasisSheafAutomorphismMulEquiv U (P.rank w) K t).hom
  change H = left.inv ≫ right.hom
  refine transition_through_unit left right H freeArrow ?_ ?_
  · exact D.overlap_onSort r l w t
  · exact basisComponent_hom_one (X := U) (P.rank w) K t Kone

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
