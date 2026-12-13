import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointGlobalRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFrames

/-! # Actual frames on the common refinement of two original chart objects -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateCommonRefinement

open AlgebraicGeometry CategoryTheory SchemeDescent

variable {X : Scheme.{u}}

/-- The entries of the intermediate cover are the actual pairwise fiber
products over the original base. -/
def intersection (C E : FppfCover.{u,u} X) : FppfCover.{u,u} X := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun _ => inferInstance }
  exact C.inter E

/-- Refine each original member by its affine open cover. This also works
when the pairwise intersection itself is nonaffine. -/
private def affineMembers (C : FppfCover.{u,u} X) : FppfCover.{u,u} X := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun _ => inferInstance }
  exact C.bind fun i => (C.X i).affineCover.changeProp (fun j =>
    ⟨inferInstanceAs (Flat ((C.X i).affineCover.f j)),
      inferInstanceAs (LocallyOfFinitePresentation ((C.X i).affineCover.f j))⟩)

/-- Project each affine refinement patch to its original fppf member to pull both frames onto one
cover in Theorem 8.6. -/
private def toMember (C : FppfCover.{u,u} X) :
    (affineMembers C).toPreZeroHypercover.Hom C.toPreZeroHypercover where
  s₀ i := i.1
  h₀ i := (C.X i.1).affineCover.f i.2
  w₀ _ := rfl

/-- The common refinement takes actual affine opens of the actual fiber
products of the two selected covers. -/
def cover (C E : FppfCover.{u,u} X) : FppfCover.{u,u} X :=
  affineMembers (intersection C E)

/-- Each chart factors through its original source member. -/
def left (C E : FppfCover.{u,u} X) :
    (cover C E).toPreZeroHypercover.Hom C.toPreZeroHypercover :=
  (toMember (intersection C E)).comp (PreZeroHypercover.interFst _ _)

/-- Each chart factors through its original target member. -/
def right (C E : FppfCover.{u,u} X) :
    (cover C E).toPreZeroHypercover.Hom E.toPreZeroHypercover :=
  (toMember (intersection C E)).comp (PreZeroHypercover.interSnd _ _)

/-- Cover lemma for Theorem 8.6. Affine opens of pairwise intersections supply affine tests on which
the two original frames can be compared. -/
theorem member_isAffine (C E : FppfCover.{u,u} X) (r : (cover C E).I₀) :
    IsAffine ((cover C E).X r) := by
  change IsAffine (Spec (((intersection C E).X r.1).affineOpenCover.X r.2))
  infer_instance

end SHIGURE.ConstrainedChanges.PolynomialCandidateCommonRefinement

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {C R : FppfCover.{u,u} T.left}
    (D : RawPairwiseGL P T C)
    (f : R.toPreZeroHypercover.Hom C.toPreZeroHypercover)

/-- An original chart frame, pulled along the actual refinement leg,
is a frame of the restriction of the original global descended carrier.
The original chart-to-global identification is its C2 counit. -/
def projectedFrame (r : R.I₀) (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Marked.freeModuleSheaf (R.X r) (P.rank z s) ≅
      ((D.globalModel z).pullback (R.f r)).str.carrier s :=
  let i := f.s₀ r
  let g := f.h₀ r
  let M := (D.globalModel z).str.carrier s
  let c := polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
    C (D.vertexData z) i s
  pullFreeFrame g (D.frame i z s ≪≫ c.symm) ≪≫
    (Scheme.Modules.pullbackComp g (C.f i)).app M ≪≫
    (Scheme.Modules.pullbackCongr (f.w₀ r)).app M

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
