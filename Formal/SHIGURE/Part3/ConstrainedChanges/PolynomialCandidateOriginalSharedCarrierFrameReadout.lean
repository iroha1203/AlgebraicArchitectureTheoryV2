import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedCarrierFrames

/-! # Read the original chart frames of the descended shared carriers -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies

/-- Cancel the two outer isomorphisms of the pulled mark formula to recover the Proposition 7.9
chart frame. -/
private theorem cancelFrameCounit {C : Type*} [Category C] {U F A B : C}
    (f : U ≅ F) (a : U ≅ A) (ε : B ≅ A) (g : F ⟶ B)
    (read : g = (f.inv ≫ a.hom) ≫ ε.inv) : f.hom ≫ g ≫ ε.hom = a.hom := by
  rw [read]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (z : P.shape.Vertex) (s : (P.signature z).SortType)
    (identity : D.OriginalCarrierOverlapOne z s)

/-- Use the global free module of the prescribed sort rank to read the Proposition 7.9 identity
frame locally. -/
private noncomputable abbrev F := Marked.freeModuleSheaf T.left (P.rank z s)

/-- The glued frame returns the original chart frame through the same vertex counit. -/
theorem originalIdentityCarrierFrame_recovers (r : cover.I₀) :
    (freeModuleSheafPullbackIso (cover.f r) (P.rank z s)).inv ≫
      (Scheme.Modules.pullback (cover.f r)).map (D.originalIdentityCarrierFrame z s identity).hom ≫
      (polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
        cover (D.vertexData z) r s).hom = (D.frame r z s).hom := by
  let ε := polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
    cover (D.vertexData z) r s
  let p := Scheme.Modules.pullback (cover.f r)
  let u := freeModuleSheafPullbackIso (cover.f r) (P.rank z s)
  let f := pullFreeFrame (cover.f r) (Iso.refl (F (T := T) z s))
  let e := D.originalIdentityCarrierMark z s identity
  have read : p.mapIso e = ε ≪≫ ((D.frame r z s).symm ≪≫ f) :=
    D.originalIdentityCarrierMark_recovers z s identity r
  have readInv : p.map e.inv = (f.inv ≫ (D.frame r z s).hom) ≫ ε.inv := congrArg Iso.inv read
  have frame : u.inv = f.hom := by
    simp only [f, pullFreeFrame, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Functor.mapIso_hom]
    change u.inv = u.inv ≫ p.map (𝟙 (F (T := T) z s))
    have mapId : p.map (𝟙 (F (T := T) z s)) = 𝟙 (p.obj (F (T := T) z s)) :=
      p.map_id (F (T := T) z s)
    exact ((congrArg (fun h => u.inv ≫ h) mapId).trans (Category.comp_id u.inv)).symm
  change u.inv ≫ p.map e.inv ≫ ε.hom = (D.frame r z s).hom
  exact (congrArg (fun h => h ≫ p.map e.inv ≫ ε.hom) frame).trans
    (cancelFrameCounit f (D.frame r z s) ε (p.map e.inv) readInv)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
