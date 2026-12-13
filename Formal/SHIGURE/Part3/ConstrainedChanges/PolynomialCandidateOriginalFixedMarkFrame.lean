import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointLocalData

/-! # The original fixed mark in the actual source and vertex frames -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open RealizationFamilies PolynomialCandidatePointLocal PolynomialCandidatePointOverlap

/-- The original numerical equality gives the corresponding free-module isomorphism. -/
def freeRankIso (X : Scheme.{u}) {m n : ℕ} (h : n = m) :
    Marked.freeModuleSheaf X m ≅ Marked.freeModuleSheaf X n :=
  (eqToIso (congrArg (Marked.freeModuleSheaf X) h)).symm

/-- Frame construction for Proposition 7.9. The pullback isomorphism for a free sheaf of the
prescribed rank identifies the source of the transported frame. -/
abbrev pullFreeFrame {X Y : Scheme.{u}} (f : Y ⟶ X) {n : ℕ} {A : X.Modules}
    (a : Marked.freeModuleSheaf X n ≅ A) :
    Marked.freeModuleSheaf Y n ≅ (Scheme.Modules.pullback f).obj A :=
  (freeModuleSheafPullbackIso f n).symm ≪≫ (Scheme.Modules.pullback f).mapIso a

/-- The actual pullback of a fixed rank cast uses the same prescribed rank
identity under the two original pulled free frames. -/
theorem pullFixedRankIso {X Y : Scheme.{u}} (f : Y ⟶ X) {m n : ℕ}
    {A B : X.Modules} (h : n = m)
    (a : Marked.freeModuleSheaf X m ≅ A) (b : Marked.freeModuleSheaf X n ≅ B) :
    (Scheme.Modules.pullback f).mapIso (a.symm ≪≫ freeRankIso X h ≪≫ b) =
      (pullFreeFrame f a).symm ≪≫ freeRankIso Y h ≪≫ pullFreeFrame f b := by
  cases h
  apply Iso.ext
  simp only [pullFreeFrame, freeRankIso, eqToIso_refl, Iso.refl_symm, Iso.refl_trans, Functor.mapIso_trans,
    Functor.mapIso_symm, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- Use agreement of the two source frames under comparison to simplify the local fixed mark formula
in Theorem 8.6. -/
private theorem fixedMarkFrame_paste {C : Type*} [Category* C] {U V A B E : C}
    (a : U ≅ A) (b : U ≅ B) (e : A ≅ B) (h : U ≅ V) (t : V ≅ E)
    (read : a ≪≫ e = b) : e ≪≫ b.symm ≪≫ h ≪≫ t = a.symm ≪≫ h ≪≫ t := by
  cases read
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (f : P.FixedBlock)

local notation "F" => PolynomialCandidateOriginalFixed.sheafModel (P.fixedData f)
local notation "ρ" => P.fixedRank f
local notation "w" => P.fixedVertex f

/-- Use absence of relations in the fixed signature to form the prescribed source frame in
Definition 8.5. -/
local instance sourceRelEmpty : IsEmpty (P.fixedSignature f).emptyTheory.signature.Rel :=
  show IsEmpty (P.fixedSignature f).Rel from inferInstance
/-- Use the absence of partial primitives to pull back the prescribed polynomial source model of
Definition 8.5. -/
local instance sourcePartialEmpty : IsEmpty (P.fixedSignature f).emptyTheory.signature.Partial :=
  show IsEmpty (P.fixedSignature f).Partial from inferInstance

/-- The fixed source has the frame of the prescribed fixed k-model pulled
along the original structural map. -/
def originalFixedFrame (s : (P.fixedSignature f).SortType) :
    Marked.freeModuleSheaf T.left (ρ s) ≅ (originalFixedSource P T f).str.carrier s :=
  canonicalPulledFrame ρ (F).str.carrier (PolynomialCandidateOriginalFixed.frame (P.fixedData f)) T.hom s

/-- Use pullback coherence and affine factorization to compare both fixed sources on each chart in
Theorem 8.6. -/
private def fixedSourceAffineComparison (r : cover.I₀) :=
  (F).pullbackCompIso T.hom (cover.f r) ≪≫ (factorModelIso F (cover.f r ≫ T.hom)).symm

/-- Use frame composition and affine factorization to read the fixed mark in its source frame in
Theorem 8.6. -/
private theorem fixedSourceFrame_factors (r : cover.I₀) (s : (P.fixedSignature f).SortType) :
    letI : Algebra k Γ(cover.X r, ⊤) :=
      SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
    canonicalPulledFrame ρ (originalFixedSource P T f).str.carrier (originalFixedFrame (P := P) (T := T) f)
        (cover.f r) s ≪≫ (sheafPolynomialCarrier (T := (P.fixedSignature f).emptyTheory) s).mapIso (fixedSourceAffineComparison (P := P) (T := T) (cover := cover) f r) =
      canonicalPulledFrame ρ (FixedSource.over (algebraMap k (↥(Γ(cover.X r, ⊤) : CommRingCat.{u}))) (P.fixedData f)).str.carrier
        (FixedSource.frame (algebraMap k (↥(Γ(cover.X r, ⊤) : CommRingCat.{u}))) (P.fixedData f)) (cover.X r).toSpecΓ s := by
  let e := PolynomialCandidateOriginalFixed.frame (P.fixedData f)
  have compRead : (sheafPolynomialCarrier (T := (P.fixedSignature f).emptyTheory) s).mapIso ((F).pullbackCompIso T.hom (cover.f r)) =
      (Scheme.Modules.pullbackComp (cover.f r) T.hom).app ((F).str.carrier s) := by
    apply Iso.ext
    exact (F).pullbackCompIso_hom_onSort T.hom (cover.f r) s
  have first := PolynomialCandidatePairwiseFrames.pulledFrame_comp ρ (F).str.carrier e T.hom (cover.f r) s
  have second := factorModelIso_frame F e (cover.f r ≫ T.hom) s
  rw [fixedSourceAffineComparison, Functor.mapIso_trans, Functor.mapIso_symm, compRead, ← Iso.trans_assoc]
  let c := ((sheafPolynomialCarrier (T := (P.fixedSignature f).emptyTheory) s).mapIso
    (factorModelIso F (cover.f r ≫ T.hom))).symm
  refine (congrArg (fun h => h ≪≫ c) first).trans ?_
  dsimp only [c]
  rw [← second, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rfl

/-- The actual local fixed mark reads the original finite rank cast in the
canonical actual frames of its prescribed fixed source and original target. -/
theorem fixedMark_onSort_frame (r : cover.I₀) (s : (P.fixedSignature f).SortType) :
    (D.fixedMark f r).onSort s =
      (canonicalPulledFrame ρ (originalFixedSource P T f).str.carrier (originalFixedFrame (P := P) (T := T) f)
        (cover.f r) s).symm ≪≫ freeRankIso (cover.X r) (P.fixedRanks f s) ≪≫
      D.frame r w ((P.fixedNames f).val.onSort s) := by
  letI : Algebra k Γ(cover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  let u := (cover.X r).toSpecΓ
  let a := FixedSource.frame (algebraMap k (↥(Γ(cover.X r, ⊤) : CommRingCat.{u}))) (P.fixedData f) s
  let b := Realization.frame (native P (D.point r)) w ((P.fixedNames f).val.onSort s)
  let c := PolynomialCandidatePointLocal.fixedMark P (D.point r) f
  let e := fixedSourceAffineComparison (P := P) (T := T) (cover := cover) f r
  have localRead : c.onSort s = a.symm ≪≫ freeRankIso _ (P.fixedRanks f s) ≪≫ b := rfl
  have lifted := pullFixedRankIso u (P.fixedRanks f s) a b
  have fixedSource := fixedSourceFrame_factors (P := P) (T := T) (cover := cover) f r s
  change (SheafPolynomialEndpointIso.conjugateByModelIso e (Iso.refl _) (c.pullback u)).onSort s = _
  rw [SheafPolynomialEndpointIso.conjugateByModelIso_onSort, SheafPolynomialEndpointIso.pullback_onSort,
    localRead, lifted]
  simpa only [Functor.mapIso_refl, Iso.refl_symm, Iso.trans_refl, Iso.trans_assoc] using
    fixedMarkFrame_paste _ _ _ (freeRankIso (cover.X r) (P.fixedRanks f s)) (pullFreeFrame u b) fixedSource

/-- On every original fixed sort the geometric overlap GL has its original
identity component, as a consequence of the given fixed preservation field. -/
theorem fixedOverlapBasis_one (r l : cover.I₀) (s : (P.fixedSignature f).SortType) :
    letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
    letI : Algebra k Γ(Limits.pullback (cover.f r) (cover.f l), ⊤) :=
      SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
    (D.comparison r l).matrices w ((P.fixedNames f).val.onSort s) = 1 := by
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  letI : Algebra k Γ(Limits.pullback (cover.f r) (cover.f l), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  let c := D.comparison r l
  have fixed := (c.toNative.vertexIso w).toNaturalLinearStateIso.toBasisFamily_eq_one_of_app_eq
    ((P.fixedNames f).val.onSort s) (fun S _ _ z => c.fixed f S s z)
  simpa only [WholeDiagramMatrixComparison.toNative, PolynomialBasisFamily.toNaturalIso_toBasisFamily] using fixed

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
