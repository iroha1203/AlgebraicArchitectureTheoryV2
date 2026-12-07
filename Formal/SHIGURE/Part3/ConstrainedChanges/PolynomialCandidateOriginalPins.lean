import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartChanges
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms

/-! # Original indexed state pins on every original native comparison

Independently framed maps first identify module-pin preservation with its
values on all coefficient algebras. The four actual OriginalDiagramIndex
point actions then retain that equation, the original index arrow and
each original comparison across all vertices.
-/

universe u
open scoped Matrix
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open scoped Matrix

/-- Composition of original independently framed maps has the existing
native matrix product; the frame cancels before any model is inserted. -/
theorem polynomialCandidateFramedMap_comp {X : Scheme.{u}}
    {A B C : X.Modules} {l m n : ℕ}
    (a : RealizationFamilies.Marked.freeModuleSheaf X l ≅ A)
    (b : RealizationFamilies.Marked.freeModuleSheaf X m ≅ B)
    (c : RealizationFamilies.Marked.freeModuleSheaf X n ≅ C)
    (H : A ⟶ B) (K : B ⟶ C) :
    freeChartLinearMapMatrixEquiv a c (H ≫ K) =
      freeChartLinearMapMatrixEquiv b c K * freeChartLinearMapMatrixEquiv a b H := by
  rw [freeChartLinearMapMatrixEquiv_apply, freeChartLinearMapMatrixEquiv_apply,
    freeChartLinearMapMatrixEquiv_apply,
    ← freeSheafLinearMapMatrix_comp X l m n]
  apply congrArg (freeSheafLinearMapMatrixEquiv X l n)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Every original module-pin equation is exactly its full-vector equation
on all algebras over the original spectrum coefficient ring. The coefficient
normalization is the existing ΓSpecIso and equality is reflected by the
existing rectangular matrix classification. -/
theorem polynomialCandidatePin_iff_allAlgebraVectors
    {R : Type u} [CommRing R]
    {A B : (Spec (.of R)).Modules} {l m n : ℕ}
    (a : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) m ≅ A)
    (b : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) n ≅ B)
    (H : A ⟶ B)
    (source : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) l ⟶ A)
    (target : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) l ⟶ B) :
    source ≫ H = target ↔
      ∀ (K : Type u) [CommRing K] [Algebra R K] (x : Fin l → K),
        (freeChartLinearMapMatrixEquiv a b H).map
            ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ
          ((freeChartLinearMapMatrixEquiv (Iso.refl _) a source).map
            ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ x) =
        (freeChartLinearMapMatrixEquiv (Iso.refl _) b target).map
          ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ x := by
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  have composite := polynomialCandidateFramedMap_comp (Iso.refl _) a b source H
  constructor
  · intro h K _ _ x
    have matrices := congrArg (freeChartLinearMapMatrixEquiv (Iso.refl _) b) h
    rw [composite] at matrices
    have mapped := congrArg (fun M => M.map ((algebraMap R K).comp e.toRingHom) *ᵥ x) matrices
    simpa only [Matrix.map_mul, Matrix.mulVec_mulVec] using mapped
  · intro h
    apply (freeChartLinearMapMatrixEquiv (Iso.refl _) b).injective
    rw [composite]
    have normalized :
        (freeChartLinearMapMatrixEquiv a b H *
            freeChartLinearMapMatrixEquiv (Iso.refl _) a source).map e =
          (freeChartLinearMapMatrixEquiv (Iso.refl _) b target).map e := by
      apply Matrix.mulVec_injective
      funext x
      simpa only [Matrix.map_mul, Matrix.mulVec_mulVec, Algebra.algebraMap_self,
        RingHom.id_comp] using h R x
    ext p q
    exact e.injective (congrFun (congrFun normalized p) q)

/-- A retained parameter is a section, so its original rank-one pin is
preserved exactly when its original value is preserved on every algebra.
Linearity derives the all-vector condition; no extra parameter action is input. -/
theorem polynomialCandidateParameterPin_iff_allAlgebraValues
    {R : Type u} [CommRing R]
    {A B : (Spec (.of R)).Modules} {m n : ℕ}
    (a : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) m ≅ A)
    (b : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) n ≅ B)
    (H : A ⟶ B)
    (source : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶ A)
    (target : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶ B) :
    source ≫ H = target ↔
      ∀ (K : Type u) [CommRing K] [Algebra R K],
        (freeChartLinearMapMatrixEquiv a b H).map
            ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ
          ((freeChartLinearMapMatrixEquiv (Iso.refl _) a source).map
            ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ
              (fun _ : Fin 1 => 1)) =
        (freeChartLinearMapMatrixEquiv (Iso.refl _) b target).map
          ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ
            (fun _ : Fin 1 => 1) := by
  rw [polynomialCandidatePin_iff_allAlgebraVectors a b H source target]
  constructor
  · intro h K _ _
    exact h K (fun _ => 1)
  · intro h K _ _ x
    have scalar : x = x 0 • (fun _ : Fin 1 => (1 : K)) := by
      funext j
      have unique : j = 0 := Subsingleton.elim _ _
      subst j
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    rw [scalar]
    simp only [Matrix.mulVec_smul]
    exact congrArg (fun y => x 0 • y) (h K)

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations

/-- Read the four actual original name actions; their order is shared source, shared target, fixed and parameter. -/
def polynomialCandidateOriginalNameFunctors
    {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    (P : I → PolynomialDiagramSpec k) (J : FiniteDiagramPresentation.{u})
    (same : ∀ i, (P i).shape = J)
    (T : PolynomialIndexedOriginalDiagrams.OriginalDiagramIndex P J same)
    (kind : Fin 4) (z : J.Vertex) : I ⥤ Type u :=
  Fin.cases (T.sharedSource.toFunctor z)
    (Fin.cases (T.sharedTarget.toFunctor z)
      (Fin.cases (T.fixed.toFunctor z) (fun _ => T.parameter.toFunctor z))) kind

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateOriginalPins
open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedNativeComparisons PolynomialTotalTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)

/-- The actual independent semantic group's original index forgetter keeps
its specified arrow literally, including nonfaithful theory actions. -/
def indexFunctor :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    IndexedSemanticDiagram P (R := R) ⥤ I := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact {
    obj := fun D => D.1
    map := fun c => c.index
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- Read one original vertex on all original native Hom; its full inverse
and the same shared vertex used by every incident edge are retained. -/
def vertexFunctor (v : Q.Vertex) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    IndexedSemanticDiagram P (R := R) ⥤ TotalCategory (polynomialTotalSemantics R) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact {
    obj := fun D => totalAtShape (P D.1) Q (same D.1) D.2 v
    map := fun c => (c.vertexIso v).hom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- Select the four actual main NativeData point families, in the same
shared-source/shared-target/fixed/parameter order as the module-pin theorem. -/
def pins (kind : Fin 4) :
    StatePins T.theory.toTheoryIndex (fun i => SemanticDiagram (P i) R)
      (T.nativeData (R := R)).model :=
  Fin.cases (T.nativeData (R := R)).sharedSource
    (Fin.cases (T.nativeData (R := R)).sharedTarget
      (Fin.cases (T.nativeData (R := R)).fixed
        (fun _ => (T.nativeData (R := R)).parameter))) kind

/-- The three original vector-label families use the original named rank
casts. Parameters retain their original names and values separately. -/
theorem vector_labels (kind : Fin 3) (K : Type u) [CommRing K] [Algebra R K]
    (v : Q.Vertex) :
    (pins (R := R) P Q same T kind.castSucc).labels K v =
      Fin.cases ((T.sharedSource.toRankedLabels T.rank_map v).vectors K)
        (Fin.cases ((T.sharedTarget.toRankedLabels T.rank_map v).vectors K)
          (fun _ => (T.fixed.toRankedLabels T.rank_map v).vectors K)) kind := by
  refine Fin.cases ?_ (fun kind => ?_) kind
  · rfl
  · refine Fin.cases ?_ (fun kind => ?_) kind
    · rfl
    · have unique : kind = 0 := Subsingleton.elim _ _
      subst kind
      rfl

/-- The actual parameter StatePins labels coincide with the fourth raw
OriginalDiagramIndex name functor used by the accepted four-pin consumer. -/
theorem parameter_labels (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex) :
    (pins (R := R) P Q same T 3).labels K v =
      polynomialCandidateOriginalNameFunctors P Q same T 3 v := rfl

/-- All four original point families are natural on every original full
native Hom, rather than only on a chosen family of comparison generators. -/
def pointNatTrans (kind : Fin 4) (K : Type u) [CommRing K] [Algebra R K]
    (v : Q.Vertex) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    indexFunctor (R := R) P Q same T ⋙ (pins (R := R) P Q same T kind).labels K v ⟶
      vertexFunctor (R := R) P Q same T v ⋙ PolynomialIndexedPoints.functor K := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  refine {
    app := fun D => (pins (R := R) P Q same T kind).point D.1 D.2 K v
    naturality := ?_ }
  intro D E c
  funext p
  change (pins (R := R) P Q same T kind).point E.1 E.2 K v
      (((pins (R := R) P Q same T kind).labels K v).map c.index p) =
    (PolynomialIndexedPoints.functor K).map (c.vertexIso v).hom
      ((pins (R := R) P Q same T kind).point D.1 D.2 K v p)
  revert p
  refine Fin.cases ?_ (fun kind => ?_) kind
  · exact fun p => (c.shared_source K v p).symm
  · refine Fin.cases ?_ (fun kind => ?_) kind
    · exact fun p => (c.shared_target K v p).symm
    · refine Fin.cases ?_ (fun _ => ?_) kind
      · exact fun p => (c.fixed K v p).symm
      · exact fun p => (c.parameter K v p).symm

section NamedVectors
variable (Name : I → Q.Vertex → Type u)
  (position : ∀ i v, Name i v → (theoryAtShape (P i) Q (same i) v).obj.signature.SortType)
  (A : OriginalNameIndex P Q same T.theory Name position)
  {i j : I} (D : SemanticDiagram (P i) R) (E : SemanticDiagram (P j) R)
  (φ : i ⟶ j) (v : Q.Vertex)
  (f : totalAtShape (P i) Q (same i) D v ⟶ totalAtShape (P j) Q (same j) E v)

/-- For an actual original name action, its sort equation is generated from
that original index. The remaining condition is exactly equality of all
original full vectors with their prescribed source and target rank casts. -/
theorem name_point_iff_vectors (base : f.base = T.theory.map φ v)
    (K : Type u) [CommRing K] [Algebra R K] :
    (∀ p : ((A.toRankedLabels T.rank_map v).vectors K).obj i,
      (PolynomialIndexedPoints.functor K).map f
        ((A.toStatePins T.rank_map (R := R)).point i D K v p) =
      (A.toStatePins T.rank_map (R := R)).point j E K v
        (((A.toRankedLabels T.rank_map v).vectors K).map φ p)) ↔
    ∀ (p : Name i v) (x : Fin (rankAtShape (P i) Q (same i) v (position i v p)) → K),
      HEq ((PolynomialIndexedPoints.functor K).map f
        ((A.toStatePins T.rank_map (R := R)).point i D K v ⟨p, x⟩)).2
        (cast (congrArg (fun n => Fin n → K)
            (congrFun (modelAtShape_rank (P j) Q (same j) E v)
              (position j v (A.map φ v p))).symm)
          (cast (congrArg (fun n => Fin n → K)
            ((A.toRankedLabels T.rank_map v).rank_map φ p).symm) x)) := by
  constructor
  · intro h p x
    exact (Sigma.ext_iff.mp (h ⟨p, x⟩)).2
  · intro h ⟨p, x⟩
    apply Sigma.ext
    · change Theory.sortMap f.base.hom (position i v p) = position j v (A.map φ v p)
      rw [base]
      exact A.sort_map φ v p
    · exact h p x

end NamedVectors

/-- The original all-vector name condition is exactly the module pin
formed by the same source and target frames and the prescribed index rank
cast. This is the actual coordinate bridge used for the first three pins. -/
theorem framed_name_pin_iff_vectors
    {A B : (AlgebraicGeometry.Spec (.of R)).Modules} {m n : ℕ}
    (a : RealizationFamilies.Marked.freeModuleSheaf (AlgebraicGeometry.Spec (.of R)) m ≅ A)
    (b : RealizationFamilies.Marked.freeModuleSheaf (AlgebraicGeometry.Spec (.of R)) n ≅ B)
    (H : A ⟶ B) (rankEq : n = m) :
    a.hom ≫ H =
        (eqToIso (congrArg (RealizationFamilies.Marked.freeModuleSheaf
          (AlgebraicGeometry.Spec (.of R))) rankEq)).inv ≫ b.hom ↔
      ∀ (K : Type u) [CommRing K] [Algebra R K] (x : Fin m → K),
        (freeChartLinearMapMatrixEquiv a b H).map
          ((algebraMap R K).comp
            (AlgebraicGeometry.Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ x =
        cast (congrArg (fun r => Fin r → K) rankEq.symm) x := by
  cases rankEq
  have sourceMatrix : freeChartLinearMapMatrixEquiv (Iso.refl _) a a.hom = 1 := by
    rw [freeChartLinearMapMatrixEquiv_apply]
    simp only [Iso.refl_hom, Iso.hom_inv_id]
    exact freeSheafLinearMapMatrix_id _ _
  have targetMatrix : freeChartLinearMapMatrixEquiv (Iso.refl _) b b.hom = 1 := by
    rw [freeChartLinearMapMatrixEquiv_apply]
    simp only [Iso.refl_hom, Iso.hom_inv_id]
    exact freeSheafLinearMapMatrix_id _ _
  have reading := polynomialCandidatePin_iff_allAlgebraVectors a b H a.hom b.hom
  simpa only [sourceMatrix, targetMatrix, Matrix.map_one, map_zero, map_one, Matrix.one_mulVec,
    eqToIso_refl, Iso.refl_inv, Category.id_comp, cast_eq] using reading

end SHIGURE.ConstrainedChanges.PolynomialCandidateOriginalPins
