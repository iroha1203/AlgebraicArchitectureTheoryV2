import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSpecPullbackData

/-! # The actual C2 vertex counit on a further scheme test -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)
  {Y : Scheme.{u}} (r : cover.I₀) (f : Y ⟶ cover.X r)

local notation "fᵣ" => cover.f r
local notation "chart" => Scheme.toSpecΓ (cover.X r)
local notation "native" => D.chartNativeData r

/-- The actual descended vertex restricted along the original cover member
and then along the given test. -/
abbrev affineTestDescendedModel (v : P.shape.Vertex) :
    SheafPolynomialModel Y (P.theory v) (P.rank v) (P.degree v).toSheaf :=
  ((D.globalModel v).pullback fᵣ).pullback f

/-- The same test applied to the original affine realization. -/
abbrev affineTestOriginalModel (v : P.shape.Vertex) :
    SheafPolynomialModel Y (P.theory v) (P.rank v) (P.degree v).toSheaf :=
  (Realization.model native v).pullback (f ≫ chart)

/-- The actual C2 counit followed by the canonical comparison for the
composite restriction of the original affine realization. -/
def affineTestCounit (v : P.shape.Vertex) :
    D.affineTestDescendedModel r f v ≅ D.affineTestOriginalModel r f v :=
  (sheafPolynomialModelPullback f).mapIso (D.localModelIso r v) ≪≫
    (Realization.model native v).pullbackCompIso chart f

/-- The original chosen coordinates read on this test using the canonical
pullback of the original standard frame. -/
abbrev affineTestOriginalFrame (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    RealizationFamilies.Marked.freeModuleSheaf Y (P.rank v s) ≅
      (D.affineTestOriginalModel r f v).str.carrier s :=
  canonicalPulledFrame (P.rank v) (Realization.model native v).str.carrier
    (Realization.frame native v) (f ≫ chart) s

/-- The framed readout uses the component of the whole C2 counit at the
original sort of the same recovered vertex. -/
def affineTestCarrierCounit (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    (D.affineTestDescendedModel r f v).str.carrier s ≅
      (D.affineTestOriginalModel r f v).str.carrier s :=
  (sheafPolynomialCarrier (X := Y) (T := P.theory v) (n := P.rank v)
    (d := (P.degree v).toSheaf) s).mapIso (D.affineTestCounit r f v)

/-- The actual descended test vertex receives the chosen frame through the
whole C2 counit, carrying every original incidence of that vertex. -/
def affineTestFrame (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    RealizationFamilies.Marked.freeModuleSheaf Y (P.rank v s) ≅
      (D.affineTestDescendedModel r f v).str.carrier s :=
  D.affineTestOriginalFrame r f v s ≪≫ (D.affineTestCarrierCounit r f v s).symm

/-- Read the inverse frame by first applying the whole actual local counit. -/
theorem affineTestFrame_inv (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    (D.affineTestFrame r f v s).inv =
      (D.affineTestCounit r f v).hom.onSort s ≫ (D.affineTestOriginalFrame r f v s).inv := rfl

/-- A transported frame is recovered by composing with the comparison. -/
private theorem transportedFrame_hom {C : Type*} [Category C] {E A B : C}
    (fr : E ≅ B) (c : A ≅ B) : (fr ≪≫ c.symm).hom ≫ c.hom = fr.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual counit is frame preserving with the chosen descended frame. -/
theorem affineTestFrame_counit (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    (D.affineTestFrame r f v s).hom ≫ (D.affineTestCounit r f v).hom.onSort s =
      (D.affineTestOriginalFrame r f v s).hom :=
  transportedFrame_hom (D.affineTestOriginalFrame r f v s)
    (D.affineTestCarrierCounit r f v s)

/-- The component of the actual affine counit is the pulled C2 carrier
counit followed by the canonical composition comparison. -/
theorem affineTestCounit_hom_onSort (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    (D.affineTestCounit r f v).hom.onSort s =
      (Scheme.Modules.pullback f).map ((D.localModelIso r v).hom.onSort s) ≫
        (Scheme.Modules.pullbackComp f chart).hom.app ((Realization.model native v).str.carrier s) := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
