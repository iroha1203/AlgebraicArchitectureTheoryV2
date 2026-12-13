import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentNativePullback

/-! # The actual fixed pin after pulling back both directions of its mark -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- Use equality of the composite base maps to identify the carrier of model pullback composition
with module transport in Theorem 8.6. -/
private theorem pullbackCompModelCarrier {X Y Z : Scheme.{u}} {K : Theory.{u}}
    [IsEmpty K.signature.Rel] [IsEmpty K.signature.Partial]
    {n : K.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds K.signature}
    (F : SheafPolynomialModel X K n d) (p : Y ⟶ X) (q : Z ⟶ Y)
    {r : Z ⟶ X} (h : q ≫ p = r) (s : K.signature.SortType) :
    (sheafPolynomialCarrier (T := K) s).mapIso
      (F.pullbackCompIso p q ≪≫ eqToIso (congrArg (fun g => F.pullback g) h)) =
        moduleCompositionIso p q r h (F.str.carrier s) := by
  cases h
  apply Iso.ext
  change ((sheafPolynomialCarrier (T := K) s).mapIso
      (F.pullbackCompIso p q ≪≫ Iso.refl _)).hom =
    (Scheme.Modules.pullbackComp q p).hom.app (F.str.carrier s) ≫ 𝟙 _
  rw [Iso.trans_refl, Category.comp_id]
  exact F.pullbackCompIso_hom_onSort p q s

/-- The canonical frame of the prescribed fixed source is carried to the
prescribed frame at the new base by the actual whole model comparison. -/
theorem originalFixedSourcePullback_frame (b : P.FixedBlock) (s : (P.fixedSignature b).SortType) :
    pullFreeFrame f.left (originalFixedFrame (P := P) (T := T) b s) ≪≫
      (sheafPolynomialCarrier (T := (P.fixedSignature b).emptyTheory) s).mapIso
        (originalFixedSourcePullback f b) =
    originalFixedFrame (P := P) (T := U) b s := by
  let F := PolynomialCandidateOriginalFixed.sheafModel (P.fixedData b)
  let a := PolynomialCandidateOriginalFixed.frame (P.fixedData b) s
  change pullFreeFrame f.left (pullFreeFrame T.hom a) ≪≫
    (sheafPolynomialCarrier (T := (P.fixedSignature b).emptyTheory) s).mapIso
      (F.pullbackCompIso T.hom f.left ≪≫ eqToIso (congrArg (fun g => F.pullback g) f.w)) =
        pullFreeFrame U.hom a
  rw [pullbackCompModelCarrier]
  exact pullFreeFrame_composition T.hom f.left f.w a

/-- Cancel the inverse comparison between compatible source frames to read the pulled fixed column
of Theorem 8.6. -/
private theorem fixedColumn_paste {C : Type*} [Category* C] {E M N L : C}
    (a : E ≅ M) (c : M ≅ N) (b : E ≅ N) (h : a ≪≫ c = b) (p : M ⟶ L) :
    b.hom ≫ c.inv ≫ p = a.hom ≫ p := by
  rw [← h, Iso.trans_hom, Category.assoc, c.hom_inv_id_assoc]

/-- The full fixed pin in its own unchanged arity undergoes the same
actual scalar pullback as every other original pinned column. -/
theorem pullbackFixedPin (b : P.FixedBlock) (s : (P.fixedSignature b).SortType) :
    (originalFixedFrame (P := P) (T := U) b s).hom ≫ (((A.pullback f).fixedMark b).onSort s).hom =
      pullFreeColumn f.left ((originalFixedFrame (P := P) (T := T) b s).hom ≫ ((A.fixedMark b).onSort s).hom) := by
  let K := (P.fixedSignature b).emptyTheory
  let e := originalFixedSourcePullback f b
  let c := (sheafPolynomialCarrier (T := K) s).mapIso e
  let a := originalFixedFrame (P := P) (T := T) b s
  let b₀ := originalFixedFrame (P := P) (T := U) b s
  let p := ((A.fixedMark b).onSort s).hom
  have raw : (((A.pullback f).fixedMark b).onSort s).hom =
      c.inv ≫ (Scheme.Modules.pullback f.left).map p := by
    change ((SheafPolynomialEndpointIso.conjugateByModelIso e.symm (Iso.refl _)
      ((A.fixedMark b).pullback f.left)).onSort s).hom = _
    simp only [SheafPolynomialEndpointIso.conjugateByModelIso_onSort, Functor.mapIso_symm,
      Functor.mapIso_refl, Iso.refl_symm, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom,
      SheafPolynomialEndpointIso.pullback_onSort, Functor.mapIso_hom, c, p]
    exact congrArg (fun h => c.inv ≫ h) (Category.comp_id ((Scheme.Modules.pullback f.left).map p))
  calc
    _ = b₀.hom ≫ c.inv ≫ (Scheme.Modules.pullback f.left).map p :=
      congrArg (fun h => b₀.hom ≫ h) raw
    _ = (pullFreeFrame f.left a).hom ≫ (Scheme.Modules.pullback f.left).map p :=
      fixedColumn_paste (pullFreeFrame f.left a) c b₀ (originalFixedSourcePullback_frame f b s) _
    _ = _ := (pullFreeColumn_comp f.left a.hom p).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
