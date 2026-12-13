import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedFrameTransitions

/-! # The descended fixed marks on the original global models -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open RealizationFamilies

/-- In the pullbacks of one global free frame, the canonical transition
is the comparison between the two induced frames. -/
theorem canonicalFramedTransition {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (M : X.Modules) (hM : IsQuasiCoherentModule M) {m : ℕ}
    (frame : Marked.freeModuleSheaf X m ≅ M) (q : Y ⟶ X) {r l : cover.I₀}
    (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l) (ha : a ≫ cover.f r = q) (hb : b ≫ cover.f l = q) :
    canonicalModuleTransition cover M hM q a b ha hb =
      (pullFreeFrame a (pullFreeFrame (cover.f r) frame)).inv ≫
        (pullFreeFrame b (pullFreeFrame (cover.f l) frame)).hom := by
  let ar := pullFreeFrame a (pullFreeFrame (cover.f r) frame)
  let bl := pullFreeFrame b (pullFreeFrame (cover.f l) frame)
  let cr := moduleCompositionIso (cover.f r) a q ha M
  let cl := moduleCompositionIso (cover.f l) b q hb M
  have hr : ar ≪≫ cr = pullFreeFrame q frame := pullFreeFrame_composition (cover.f r) a ha frame
  have hl : bl ≪≫ cl = pullFreeFrame q frame := pullFreeFrame_composition (cover.f l) b hb frame
  have eq := congrArg (fun z : _ ⟶ _ => ar.inv ≫ z ≫ cl.inv) (congrArg Iso.hom (hr.trans hl.symm))
  refine (canonicalModuleTransition_eq_composition cover M hM q a b ha hb).trans ?_
  simpa only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using eq

/-- A common rank isomorphism in both frame pairs gives compatibility of fixed marks in Theorem 8.6.
-/
private theorem fixedRankFrameSquare {𝒜 : Type*} [Category* 𝒜]
    {U V A A' B B' : 𝒜} (a : U ≅ A) (a' : U ≅ A')
    (b : V ≅ B) (b' : V ≅ B') (h : U ≅ V) :
    (a.symm ≪≫ h ≪≫ b).hom ≫ (b.inv ≫ b'.hom) =
      (a.inv ≫ a'.hom) ≫ (a'.symm ≪≫ h ≪≫ b').hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (f : P.FixedBlock)

local notation "w" => P.fixedVertex f
local notation "F" => originalFixedSource P T f
/-- Use the fixed names of Definition 8.5 to type the descended mark over the specified vertex
theory. -/
private abbrev originalFixedInterpretation (f : P.FixedBlock) :
    Interpretation (P.fixedSignature f).emptyTheory (P.theory (P.fixedVertex f)) :=
  (P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f))

local notation "i" => originalFixedInterpretation f

/-- Use absence of relation symbols in the fixed signature to apply polynomial reduct descent in
Theorem 8.6. -/
local instance fixedRelEmpty : IsEmpty (P.fixedSignature f).emptyTheory.signature.Rel :=
  show IsEmpty (P.fixedSignature f).Rel from inferInstance
/-- The fixed signature excludes partial operations as needed for polynomial mark descent in Theorem
8.6. -/
local instance fixedPartialEmpty : IsEmpty (P.fixedSignature f).emptyTheory.signature.Partial :=
  show IsEmpty (P.fixedSignature f).Partial from inferInstance

/-- The original fixed-section GL identities give ordinary compatibility
of the actual local fixed marks, with their original source and target. -/
theorem originalFixedMark_compatible :
    PolynomialFixedReductCompatible (P.equation w) (P.rank w) (P.degree w).toSheaf cover
      (D.vertexData w) F i (D.fixedMark f) := by
  apply (polynomialFixedReductCompatible_iff_original (P.equation w) (P.rank w) (P.degree w).toSheaf
    cover (D.vertexData w) F i (D.fixedMark f)).2
  intro s Y q r l a b ha hb
  let t := (P.fixedNames f).val.onSort s
  let x := pullFreeFrame (cover.f r) (originalFixedFrame (P := P) (T := T) f s)
  let y := pullFreeFrame (cover.f l) (originalFixedFrame (P := P) (T := T) f s)
  let u := D.frame r w t
  let v := D.frame l w t
  let xa := pullFreeFrame a x
  let yb := pullFreeFrame b y
  let ua := pullFreeFrame a u
  let vb := pullFreeFrame b v
  let h := freeRankIso Y (P.fixedRanks f s)
  have left : (Scheme.Modules.pullback a).map ((D.fixedMark f r).onSort s).hom =
      (xa.symm ≪≫ h ≪≫ ua).hom :=
    congrArg Iso.hom ((congrArg (fun k => (Scheme.Modules.pullback a).mapIso k)
      (D.fixedMark_onSort_frame f r s)).trans (pullFixedRankIso a (P.fixedRanks f s) x u))
  have right : (Scheme.Modules.pullback b).map ((D.fixedMark f l).onSort s).hom =
      (yb.symm ≪≫ h ≪≫ vb).hom :=
    congrArg Iso.hom ((congrArg (fun k => (Scheme.Modules.pullback b).mapIso k)
      (D.fixedMark_onSort_frame f l s)).trans (pullFixedRankIso b (P.fixedRanks f s) y v))
  have source := canonicalFramedTransition cover ((F).str.carrier s) ((F).carrierRank s).1.quasiCoherent
    (originalFixedFrame (P := P) (T := T) f s) q a b ha hb
  have target : ((D.vertexData w).hom q a b ha hb).onSort t = ua.inv ≫ vb.hom :=
    (polynomialCarrierDescentData_hom (P.theory w) (P.rank w) (P.degree w).toSheaf
      cover (D.vertexData w) q a b ha hb t).symm.trans (D.fixedTestCarrierTransition f q a b ha hb s)
  exact (congrArg₂ (fun l r => l ≫ r) left target).trans
    ((fixedRankFrameSquare xa yb ua vb h).trans
      (congrArg₂ (fun l r => l ≫ r) source right).symm)

/-- Apply fixed reduct descent to compatible chart marks for the unique global identification of
Theorem 8.6. -/
private theorem existsUnique_originalDescendedFixedMark :
    ∃! c : SheafPolynomialEndpointIso i F (D.globalModel w),
      ∀ (r : cover.I₀) (s : (P.fixedSignature f).SortType),
        (Scheme.Modules.pullback (cover.f r)).mapIso (c.onSort s) =
          (polynomialMixedNormalizedFixedReduct (P.equation w) (P.rank w) (P.degree w).toSheaf
            cover (D.vertexData w) F i (D.fixedMark f) r).onSort s :=
  polynomialMixedFixedReduct_existsUnique (P.equation w) (P.rank w) (P.degree w).toSheaf cover
    (D.vertexData w) F i (D.fixedMark f) (D.originalFixedMark_compatible f)

/-- AC03's native fixed-reduct descent produces the whole original fixed
mark on the same generated global model as the original execution vertex. -/
def originalDescendedFixedMark : SheafPolynomialEndpointIso i F (D.globalModel w) :=
  Classical.choose (existsUnique_originalDescendedFixedMark D f).exists

/-- Both directions of the generated fixed mark recover the original local
fixed mark through the same descended vertex counit. -/
theorem originalDescendedFixedMark_recovers (r : cover.I₀) (s : (P.fixedSignature f).SortType) :
    (Scheme.Modules.pullback (cover.f r)).mapIso ((D.originalDescendedFixedMark f).onSort s) ≪≫
        polynomialDescendedLocalCarrierIso (P.equation w) (P.rank w) (P.degree w).toSheaf
          cover (D.vertexData w) r ((P.fixedNames f).val.onSort s) =
      (D.fixedMark f r).onSort s :=
  polynomialMixedFixedReduct_original_recovers
    (P.equation w) (P.rank w) (P.degree w).toSheaf cover (D.vertexData w) F i (D.fixedMark f)
    (D.originalDescendedFixedMark f)
    (Classical.choose_spec (existsUnique_originalDescendedFixedMark D f).exists) r s

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
