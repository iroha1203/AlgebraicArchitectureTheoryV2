import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientVertexNatural
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePullbackSquare

/-! # The vertex square on a common test scheme

## Implementation notes

Both paths start at the same execution vertex. Compare the
pulled counit with the original coefficient compositor.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "pulled" => (fun i => OriginalExtraCoordinates.pullback f (decl i))

variable (v : S.Vertex) (X Y : Σ i, RecordedCandidate decl i)
variable {Z W : Scheme.{u}} (p : W ⟶ T.left) (q : Z ⟶ W) (g : Z ⟶ U.left)
    (h : g ≫ f.left = q ≫ p)

/-- The composite comparison of Theorem 8.6 at one vertex:
first pull the chosen comparison, then change routes. -/
def routeIso {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (L : A ⥤ B) (K : B ⥤ C) (P : A ⥤ D) (Q : D ⥤ C) (c : L ⋙ K ≅ P ⋙ Q)
    {x : A} {r : B} (i : r ≅ L.obj x) : K.obj r ≅ Q.obj (P.obj x) :=
  K.mapIso i ≪≫ c.app x

/-- Theorem 8.6 restricts a commuting vertex square by functoriality
and the original comparison of its two routes. -/
private theorem restrictSquare {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (L : A ⥤ B) (K : B ⥤ C) (P : A ⥤ D) (Q : D ⥤ C) (c : L ⋙ K ≅ P ⋙ Q)
    {x y : A} {r t : B} (a : x ⟶ y) (b : r ⟶ t) (i : r ≅ L.obj x) (j : t ≅ L.obj y)
    (sq : b ≫ j.hom = i.hom ≫ L.map a) :
    K.map b ≫ (routeIso L K P Q c j).hom = (routeIso L K P Q c i).hom ≫ Q.map (P.map a) := by
  have eqn : K.map b ≫ K.map j.hom = K.map i.hom ≫ K.map (L.map a) := by
    rw [← K.map_comp, sq, K.map_comp]
  have nat := c.hom.naturality a
  simp only [Functor.comp_map] at nat
  simp only [routeIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, ← Category.assoc, eqn]
  rw [Category.assoc, Category.assoc, nat]

/-- Pulling an identified lift to the test of Theorem 8.6
gives the same vertex map as restricting the original comparison. -/
theorem vertexRoute_natural (R Q : Σ i, RecordedCandidate pulled i)
    (i : recordedVertex (same := same) pulled v R ≅
      (nativePolynomialPullback f.left).obj (recordedVertex (same := same) decl v X))
    (j : recordedVertex (same := same) pulled v Q ≅
      (nativePolynomialPullback f.left).obj (recordedVertex (same := same) decl v Y))
    (a : RecordedMatrixHom J decl X Y) (b : RecordedMatrixHom J pulled R Q)
    (sq : recordedVertexMap J pulled v R Q b ≫ j.hom =
      i.hom ≫ (nativePolynomialPullback f.left).map (recordedVertexMap J decl v X Y a)) :
    (nativePolynomialPullback g).map (recordedVertexMap J pulled v R Q b) ≫ (routeIso
      (nativePolynomialPullback f.left) (nativePolynomialPullback g)
      (nativePolynomialPullback p) (nativePolynomialPullback q) (nativePullbackSquare f.left g p q h) j).hom =
      (routeIso
      (nativePolynomialPullback f.left) (nativePolynomialPullback g)
      (nativePolynomialPullback p) (nativePolynomialPullback q) (nativePullbackSquare f.left g p q h) i).hom ≫
        (nativePolynomialPullback q).map ((nativePolynomialPullback p).map (recordedVertexMap J decl v X Y a)) := by
  exact restrictSquare (nativePolynomialPullback f.left) (nativePolynomialPullback g)
    (nativePolynomialPullback p) (nativePolynomialPullback q) (nativePullbackSquare f.left g p q h)
    (x := recordedVertex (same := same) decl v X) (y := recordedVertex (same := same) decl v Y)
    (r := recordedVertex (same := same) pulled v R) (t := recordedVertex (same := same) pulled v Q)
    (recordedVertexMap J decl v X Y a) (recordedVertexMap J pulled v R Q b) i j sq

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
