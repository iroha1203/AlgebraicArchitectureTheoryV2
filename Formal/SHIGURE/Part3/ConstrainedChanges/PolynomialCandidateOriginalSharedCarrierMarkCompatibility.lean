import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedCarrierTransitions
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedMarkDescent
import Formal.SHIGURE.Part2.Schemes.AffineModuleEpimorphisms

/-! # Compatibility of the original chart frames on shared carriers -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies

/-- Pull back a transition between equal-rank frames to compare the local marks in Proposition 7.9.
-/
private theorem map_frameTransition {X Y : Scheme.{u}} (a : Y ⟶ X) {m : ℕ} {A B : X.Modules}
    (f : Marked.freeModuleSheaf X m ≅ A) (g : Marked.freeModuleSheaf X m ≅ B) :
    (Scheme.Modules.pullback a).map (f.inv ≫ g.hom) =
      (pullFreeFrame a f).inv ≫ (pullFreeFrame a g).hom := by
  simp only [pullFreeFrame, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- Cancel intermediate frames when all four maps are frame transitions in the Proposition 7.9 mark
square. -/
private theorem frameTransitionSquare {C : Type*} [Category C] {F A B A' B' : C}
    (a : F ≅ A) (b : F ≅ B) (a' : F ≅ A') (b' : F ≅ B')
    (m : A ⟶ A') (n : B ⟶ B') (H : A ⟶ B) (K : A' ⟶ B')
    (hm : m = a.inv ≫ a'.hom) (hn : n = b.inv ≫ b'.hom)
    (hH : H = a.inv ≫ b.hom) (hK : K = a'.inv ≫ b'.hom) :
    m ≫ K = H ≫ n := by
  rw [hm, hn, hH, hK]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (z : P.shape.Vertex) (s : (P.signature z).SortType)
    (identity : D.OriginalCarrierOverlapOne z s)

/-- Use pullbacks of the free module of the declared rank as targets of the Proposition 7.9 shared
marks. -/
private abbrev F := Marked.freeModuleSheaf T.left (P.rank z s)

/-- The original chart frame reads the same canonical pulled free carrier. -/
def originalSharedLocalMark (r : cover.I₀) :
    (D.model r z).str.carrier s ≅ (Scheme.Modules.pullback (cover.f r)).obj (F (T := T) z s) :=
  (D.frame r z s).symm ≪≫ pullFreeFrame (cover.f r) (Iso.refl _)

include identity in
/-- These marks commute with the actual transition of the same vertex carrier. -/
theorem originalSharedLocalMark_compatible :
    PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf cover
      (D.vertexData z) s (F (T := T) z s) (freeModuleSheaf_quasiCoherent T.left (P.rank z s))
      (D.originalSharedLocalMark z s) := by
  intro Y q r l a b ha hb
  let f := Iso.refl (F (T := T) z s)
  have hF := canonicalFramedTransition cover (F (T := T) z s)
    (freeModuleSheaf_quasiCoherent T.left (P.rank z s)) f q a b ha hb
  have hD := D.originalCarrierTestTransition_of_one z s identity q a b ha hb
  exact frameTransitionSquare
    (pullFreeFrame a (D.frame r z s)) (pullFreeFrame b (D.frame l z s))
    (pullFreeFrame a (pullFreeFrame (cover.f r) f)) (pullFreeFrame b (pullFreeFrame (cover.f l) f))
    ((Scheme.Modules.pullback a).map (D.originalSharedLocalMark z s r).hom)
    ((Scheme.Modules.pullback b).map (D.originalSharedLocalMark z s l).hom) _ _
    (map_frameTransition a (D.frame r z s) (pullFreeFrame (cover.f r) f))
    (map_frameTransition b (D.frame l z s) (pullFreeFrame (cover.f l) f)) hD hF

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
