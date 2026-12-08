import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExecution

/-! # Pullback of the independently specified original marked data -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- Compare the actual pullback of the original prescribed fixed model with
the same prescribed model over the new base. -/
def originalFixedSourcePullback (b : P.FixedBlock) :
    (originalFixedSource P T b).pullback f.left ≅ originalFixedSource P U b :=
  let F := PolynomialCandidateOriginalFixed.sheafModel (P.fixedData b)
  F.pullbackCompIso T.hom f.left ≪≫ eqToIso (congrArg (fun g => F.pullback g) f.w)

/-- Precompose a pulled global column by the canonical free-sheaf comparison. -/
def pullFreeColumn {X Y : Scheme.{u}} (g : Y ⟶ X) {n : ℕ} {M : X.Modules}
    (p : Marked.freeModuleSheaf X n ⟶ M) :
    Marked.freeModuleSheaf Y n ⟶ (Scheme.Modules.pullback g).obj M :=
  (freeModuleSheafPullbackIso g n).inv ≫ (Scheme.Modules.pullback g).map p

/-- Pulling an original column followed by a module map preserves their composition. -/
theorem pullFreeColumn_comp {X Y : Scheme.{u}} (g : Y ⟶ X) {n : ℕ} {M N : X.Modules}
    (p : Marked.freeModuleSheaf X n ⟶ M) (h : M ⟶ N) :
    pullFreeColumn g (p ≫ h) = pullFreeColumn g p ≫ (Scheme.Modules.pullback g).map h := by
  simp only [pullFreeColumn, Functor.map_comp, Category.assoc]

/-- Pulling the forward map of a free frame gives the forward map of the pulled frame. -/
theorem pullFreeColumn_frame_hom {X Y : Scheme.{u}} (g : Y ⟶ X) {n : ℕ} {M : X.Modules}
    (p : Marked.freeModuleSheaf X n ≅ M) :
    pullFreeColumn g p.hom = (pullFreeFrame g p).hom := rfl

/-- Pull back the actual original generators and every name of the
independent diagram, along an arbitrary morphism of base schemes. -/
def pullback : IndependentMarkedDiagram P U where
  model z := (A.model z).pullback f.left
  edge e := (A.edge e).pullback f.left
  fixedMark b := SheafPolynomialEndpointIso.conjugateByModelIso
    (originalFixedSourcePullback f b).symm (Iso.refl _) ((A.fixedMark b).pullback f.left)
  sharedFrame z s hs := pullFreeFrame f.left (A.sharedFrame z s hs)
  sharedComm e s hs := by
    change (pullFreeFrame f.left (A.sharedFrame e.1 s (isOriginalSharedSource P e s hs))).hom ≫
      (Scheme.Modules.pullback f.left).map ((A.edge e).onSort s) =
       (rankFrame (P.sharedRanks e s hs) (pullFreeFrame f.left
         (A.sharedFrame e.2.1 ((P.interpretation e).onSort s) (isOriginalSharedTarget P e s hs)))).hom
    rw [← pullFrame_rankFrame, ← pullFreeColumn_frame_hom, ← pullFreeColumn_frame_hom,
      ← pullFreeColumn_comp, A.sharedComm e s hs]
  parameter p := pullFreeColumn f.left (A.parameter p)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
