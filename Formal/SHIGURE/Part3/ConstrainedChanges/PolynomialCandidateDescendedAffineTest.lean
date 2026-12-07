import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDescendedAffineVertex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointLocalLaws

/-! # Original descended generators on further scheme tests -/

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

/-- The actual descended original generator, restricted through the same
two test maps as those of its two vertex models. -/
abbrev affineTestDescendedChange (h : P.shape.Edge) :
    SheafPolynomialChange (P.interpretation h) (D.affineTestDescendedModel r f h.1)
      (D.affineTestDescendedModel r f h.2.1) :=
  ((D.localDiagram.descendedChange D.originalPointLocalLaws h).pullback fᵣ).pullback f

/-- The original affine realization's generator restricted to the same test. -/
abbrev affineTestOriginalChange (h : P.shape.Edge) :
    SheafPolynomialChange (P.interpretation h) (D.affineTestOriginalModel r f h.1)
      (D.affineTestOriginalModel r f h.2.1) :=
  (Realization.edge native h).pullback (f ≫ chart)

/-- The actual C2 recovering square on the original cover member, before
applying any further scheme-test morphism or reading any coefficient. -/
private theorem localGenerator_counit (h : P.shape.Edge) (s : (P.signature h.1).SortType) :
    ((D.localDiagram.descendedChange D.originalPointLocalLaws h).pullback fᵣ).onSort s ≫
        (D.localModelIso r h.2.1).hom.onSort ((P.interpretation h).onSort s) =
      (D.localModelIso r h.1).hom.onSort s ≫ (D.edge h r).onSort s := by
  have localRead := D.localDiagram.descendedChange_recovers D.originalPointLocalLaws h r s
  change ((D.localDiagram.descendedChange D.originalPointLocalLaws h).pullback fᵣ).onSort s =
    ((polynomialMixedNormalizedLocalChange (P.equation h.1) (P.equation h.2.1)
      (P.rank h.1) (P.rank h.2.1) (P.degree h.1).toSheaf (P.degree h.2.1).toSheaf
      cover (D.vertexData h.1) (D.vertexData h.2.1) (P.interpretation h) (D.edge h) r).onSort s)
    at localRead
  rw [localRead]
  change (SheafPolynomialChange.conjugateByModelIso
    (D.localModelIso r h.1) (D.localModelIso r h.2.1) (D.edge h r)).onSort s ≫ _ = _
  rw [SheafPolynomialChange.conjugateByModelIso_onSort]
  let t := (P.interpretation h).onSort s
  let c := D.localModelIso r h.2.1
  have inv : (D.localModelIso r h.2.1).inv.onSort ((P.interpretation h).onSort s) ≫
      (D.localModelIso r h.2.1).hom.onSort ((P.interpretation h).onSort s) =
        𝟙 ((D.model r h.2.1).str.carrier ((P.interpretation h).onSort s)) :=
    (sheafPolynomial_comp_onSort c.inv c.hom t).symm.trans
      (congrArg (fun e : D.model r h.2.1 ⟶ D.model r h.2.1 => e.onSort t) c.inv_hom_id)
  simp only [Category.assoc, inv, Category.comp_id]

/-- Each actual restricted mixed generator (including noninvertible ones)
commutes with both actual C2 counits of its endpoints. -/
theorem affineTestGenerator_counit (h : P.shape.Edge) (s : (P.signature h.1).SortType) :
    (D.affineTestDescendedChange r f h).onSort s ≫
        (D.affineTestCounit r f h.2.1).hom.onSort ((P.interpretation h).onSort s) =
      (D.affineTestCounit r f h.1).hom.onSort s ≫
        (D.affineTestOriginalChange r f h).onSort s := by
  let t := (P.interpretation h).onSort s
  let F := Scheme.Modules.pullback f
  let c := Scheme.Modules.pullbackComp f chart
  let A := Realization.model native h.1
  let B := Realization.model native h.2.1
  let H := (Realization.edge native h).onSort s
  have loc := congrArg (fun p => F.map p) (D.localGenerator_counit r h s)
  simp only [Functor.map_comp] at loc
  have comp := c.hom.naturality H
  change (F.map (((D.localDiagram.descendedChange D.originalPointLocalLaws h).pullback fᵣ).onSort s)) ≫
      F.map ((D.localModelIso r h.2.1).hom.onSort t) ≫ c.hom.app (B.str.carrier t) =
    (F.map ((D.localModelIso r h.1).hom.onSort s) ≫ c.hom.app (A.str.carrier s)) ≫
      (Scheme.Modules.pullback (f ≫ chart)).map H
  simp only [Category.assoc]
  rw [← Category.assoc, loc, Category.assoc]
  exact congrArg (fun p => F.map ((D.localModelIso r h.1).hom.onSort s) ≫ p) comp

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
