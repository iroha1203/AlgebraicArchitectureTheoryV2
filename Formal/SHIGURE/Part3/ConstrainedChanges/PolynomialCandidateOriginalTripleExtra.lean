import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalOverlapExtra

/-! # The original extra inverse cocycle on the actual triple overlap

The original matrix cocycle gives the same destination coordinate array
by the two successive changes and by the direct change of frame.
Each inverse is determined by that route's last unit value.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
open PolynomialRealizations SemanticChanges.CompletionCandidates MvPolynomial

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

local notation "memberTest" => PolynomialEvaluationChart.coverTest T cover
local notation "overlapTest" => pairTest T cover

/-- The original triple test retains its map over the fixed base via the
projection to the original outer overlap. -/
abbrev extraTripleTest (r s t : cover.I₀) : Over (Spec (.of k)) :=
  Over.mk (pairwiseTripleOuter cover.f r s t ≫ (overlapTest r t).hom)

/-- The outer projection of the original triple test over the fixed base. -/
private def tripleOuterMap (r s t : cover.I₀) : extraTripleTest (T := T) r s t ⟶ overlapTest r t :=
  Over.homMk (pairwiseTripleOuter cover.f r s t) rfl

/-- The outer double-overlap coordinates after actual pullback to the triple. -/
def extraTripleSource (r s t : cover.I₀) :
    letI := SHIGURE.globalSectionsAlgebra (extraTripleTest (T := T) r s t)
    CandidateDiagram P Γ((extraTripleTest (T := T) r s t).left, ⊤) := by
  letI := SHIGURE.globalSectionsAlgebra (overlapTest r t)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f t), ⊤) :=
    SHIGURE.globalSectionsAlgebra (overlapTest r t)
  letI := SHIGURE.globalSectionsAlgebra (extraTripleTest (T := T) r s t)
  exact (D.overlapSourceCandidate r t).mapCoefficients
    (SHIGURE.globalSectionsMap (tripleOuterMap (T := T) r s t))

/-- The original destination candidate after actual pullback to the triple. -/
def extraTripleTarget (r s t : cover.I₀) :
    letI := SHIGURE.globalSectionsAlgebra (extraTripleTest (T := T) r s t)
    CandidateDiagram P Γ((extraTripleTest (T := T) r s t).left, ⊤) := by
  letI := SHIGURE.globalSectionsAlgebra (overlapTest r t)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f t), ⊤) :=
    SHIGURE.globalSectionsAlgebra (overlapTest r t)
  letI := SHIGURE.globalSectionsAlgebra (extraTripleTest (T := T) r s t)
  exact (D.overlapTargetCandidate r t).mapCoefficients
    (SHIGURE.globalSectionsMap (tripleOuterMap (T := T) r s t))

/-- The original forward matrices on the first overlap after pullback to
the actual triple. -/
def extraTripleFirstGL (r s t : cover.I₀) :
    P.ComparisonMatrices Γ((extraTripleTest (T := T) r s t).left, ⊤) := by
  letI := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI := SHIGURE.globalSectionsAlgebra (memberTest s)
  letI : Algebra k Γ(cover.X s, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest s)
  letI := SHIGURE.globalSectionsAlgebra (overlapTest r s)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f s), ⊤) :=
    SHIGURE.globalSectionsAlgebra (overlapTest r s)
  exact fun v => PolynomialBasisFamily.mapRing
    (pullback.fst (pullback.snd (cover.f r) (cover.f s))
      (pullback.fst (cover.f s) (cover.f t))).appTop.hom ((D.comparison r s).matrices v)

/-- The original forward matrices on the second overlap after pullback to
the actual triple. -/
def extraTripleSecondGL (r s t : cover.I₀) :
    P.ComparisonMatrices Γ((extraTripleTest (T := T) r s t).left, ⊤) := by
  letI := SHIGURE.globalSectionsAlgebra (memberTest s)
  letI : Algebra k Γ(cover.X s, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest s)
  letI := SHIGURE.globalSectionsAlgebra (memberTest t)
  letI : Algebra k Γ(cover.X t, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest t)
  letI := SHIGURE.globalSectionsAlgebra (overlapTest s t)
  letI : Algebra k Γ(pullback (cover.f s) (cover.f t), ⊤) :=
    SHIGURE.globalSectionsAlgebra (overlapTest s t)
  exact fun v => PolynomialBasisFamily.mapRing
    (pullback.snd (pullback.snd (cover.f r) (cover.f s))
      (pullback.fst (cover.f s) (cover.f t))).appTop.hom ((D.comparison s t).matrices v)

/-- The outer comparison after pullback to the actual triple is the
product of the two pulled original comparisons. -/
private theorem tripleMatrixProduct (r s t : cover.I₀) :
    letI := SHIGURE.globalSectionsAlgebra (memberTest r)
    letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest r)
    letI := SHIGURE.globalSectionsAlgebra (memberTest t)
    letI : Algebra k Γ(cover.X t, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest t)
    letI := SHIGURE.globalSectionsAlgebra (overlapTest r t)
    letI : Algebra k Γ(pullback (cover.f r) (cover.f t), ⊤) :=
      SHIGURE.globalSectionsAlgebra (overlapTest r t)
    letI := SHIGURE.globalSectionsAlgebra (extraTripleTest (T := T) r s t)
    let a := (D.comparison r t).mapCoefficients
      (SHIGURE.globalSectionsMap (tripleOuterMap (T := T) r s t))
    a.matrices = D.extraTripleSecondGL r s t * D.extraTripleFirstGL r s t := by
  letI := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI := SHIGURE.globalSectionsAlgebra (memberTest t)
  letI : Algebra k Γ(cover.X t, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest t)
  letI := SHIGURE.globalSectionsAlgebra (overlapTest r t)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f t), ⊤) :=
    SHIGURE.globalSectionsAlgebra (overlapTest r t)
  letI := SHIGURE.globalSectionsAlgebra (extraTripleTest (T := T) r s t)
  funext v
  exact D.cocycle r s t v

/-- On the actual triple, the two-step change of the original raw array
reads the same destination as the original pulled outer comparison. -/
theorem extraTripleReadout (r s t : cover.I₀) :
    letI := SHIGURE.globalSectionsAlgebra (extraTripleTest (T := T) r s t)
    ((D.extraTripleSource r s t).data.changeChart (D.extraTripleFirstGL r s t)).changeChart
      (D.extraTripleSecondGL r s t) = (D.extraTripleTarget r s t).data := by
  letI := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest r)
  letI := SHIGURE.globalSectionsAlgebra (memberTest t)
  letI : Algebra k Γ(cover.X t, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest t)
  letI := SHIGURE.globalSectionsAlgebra (overlapTest r t)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f t), ⊤) :=
    SHIGURE.globalSectionsAlgebra (overlapTest r t)
  letI := SHIGURE.globalSectionsAlgebra (extraTripleTest (T := T) r s t)
  let a : WholeDiagramMatrixComparison (D.extraTripleSource r s t).toSemantic
      (D.extraTripleTarget r s t).toSemantic :=
    (D.comparison r t).mapCoefficients
      (SHIGURE.globalSectionsMap (tripleOuterMap (T := T) r s t))
  rw [PolynomialDiagramSpec.RawData.changeChart_comp]
  exact (congrArg (D.extraTripleSource r s t).data.changeChart
    (D.tripleMatrixProduct r s t).symm).trans a.changeChart_eq

/-- Any inverse of the value obtained along the two original GL steps
equals the outer comparison's generated inverse on the actual triple.
Existence is supplied by the last original candidate after coefficient
pullback. Both routes use the final read value. -/
theorem overlapExtraInverseCocycle (r s t : cover.I₀) (j : P.UnitName) :
    letI := SHIGURE.globalSectionsAlgebra (extraTripleTest (T := T) r s t)
    let x := ((D.extraTripleSource r s t).data.changeChart (D.extraTripleFirstGL r s t)).changeChart
      (D.extraTripleSecondGL r s t)
    let inverse := (D.extraTripleTarget r s t).unitInverse j
    inverse * aeval x.coordinates (P.unitValue j) = 1 ∧
      ∀ a, a * aeval x.coordinates (P.unitValue j) = 1 → a = inverse := by
  letI := SHIGURE.globalSectionsAlgebra (extraTripleTest (T := T) r s t)
  let d := D.extraTripleTarget r s t
  dsimp only
  rw [D.extraTripleReadout r s t]
  have unit : IsUnit (aeval d.data.coordinates (P.unitValue j)) :=
    isUnit_iff_exists_inv'.mpr ⟨d.unitInverse j, d.unitEquation j⟩
  exact ⟨d.unitEquation j, fun _ h => unit.mul_right_cancel (h.trans (d.unitEquation j).symm)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
