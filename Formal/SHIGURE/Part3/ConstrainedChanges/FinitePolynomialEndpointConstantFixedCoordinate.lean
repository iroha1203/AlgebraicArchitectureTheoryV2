import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointCoordinateComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointProbeEvaluation

/-! # Actual comparison invariance of the fixed matrix coordinates at a singleton index -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams PolynomialIndexedCoefficients PolynomialTotalTerminals
  PolynomialIndexedNativeComparisons

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] [Subsingleton I]
  (spec : PolynomialDiagramSpec k)
  (T : OriginalDiagramIndex (fun _ : I => spec) spec.shape (fun _ => rfl))
  (v : spec.shape.Vertex)

variable {D E : IndexedSemanticDiagram (fun _ : I => spec) (R := R)}
  (γ : Comparison T.theory.toTheoryIndex (OriginalDiagramIndex.nativeData (R := R) T) D E)
  (thin : ∀ (i : I) (f : i ⟶ i), f = 𝟙 i)
  (K : Type u) [CommRing K] [Algebra R K]

/-- The rank transport never changes the original sort tag. -/
private theorem rankPointsEquiv_fst {σ : Type u} {m n : σ → ℕ}
    (h : m = n) (L : Type u) (p : Σ s, Fin (m s) → L) :
    (rankPointsEquiv h L p).1 = p.1 := by
  cases h
  rfl

/-- The inverse rank transport never changes the original sort tag. -/
private theorem rankPointsEquiv_symm_fst {σ : Type u} {m n : σ → ℕ}
    (h : m = n) (L : Type u) (p : Σ s, Fin (n s) → L) :
    ((rankPointsEquiv h L).symm p).1 = p.1 := by
  cases h
  rfl

include thin in
/-- Over a singleton index, the actual original comparison has identity
quotient theory part at the selected vertex. -/
private theorem constantFixedComparison_base :
    (γ.vertexIso v).hom.base = 𝟙 _ := by
  obtain ⟨i, D⟩ := D
  obtain ⟨j, E⟩ := E
  have sameIndex : j = i := Subsingleton.elim j i
  subst j
  have identity : γ.index = 𝟙 i := thin i γ.index
  rw [γ.vertex_base v, identity]
  exact (T.theory.toTheoryIndex.theory v).map_id i

include thin in
/-- The actual native readout preserves the labelled sort when the
original comparison lies over that identity theory component. -/
private theorem constantFixedComparison_sort
    (p : Σ s, Fin (rankAtShape spec spec.shape rfl v s) → K) :
    (externalEndpointPointEquiv (fun _ : I => spec) spec.shape (fun _ => rfl) (D := D) (E := E) v (γ.vertexIso v) K p).1 = p.1 := by
  rw [externalEndpointPointEquiv_apply]
  let src := originalPointEquiv spec spec.shape rfl K D.2 v
  let tgt := originalPointEquiv spec spec.shape rfl K E.2 v
  change (tgt.symm (PolynomialIndexedPoints.map K (γ.vertexIso v).hom (src p))).1 = p.1
  let y := PolynomialIndexedPoints.map K (γ.vertexIso v).hom (src p)
  have read : (tgt.symm y).1 = y.1 :=
    rankPointsEquiv_fst (modelAtShape_rank spec spec.shape rfl E.2 v) K y
  have mapSort (z : PolynomialIndexedPoints.Points K (totalAtShape spec spec.shape rfl D.2 v)) :
      (PolynomialIndexedPoints.map K (γ.vertexIso v).hom z).1 =
        Theory.sortMap (γ.vertexIso v).hom.base.hom z.1 := by
    rcases z with ⟨s, x⟩
    rfl
  change (tgt.symm y).1 = p.1
  rw [read]
  change (PolynomialIndexedPoints.map K (γ.vertexIso v).hom (src p)).1 = p.1
  rw [mapSort, constantFixedComparison_base spec T v γ thin]
  change Theory.sortMap (𝟙 (theoryAtShape spec spec.shape rfl v).obj) (src p).1 = p.1
  rw [Theory.sortMap_id]
  exact rankPointsEquiv_symm_fst (modelAtShape_rank spec spec.shape rfl D.2 v) K p

include thin in
/-- All full vectors at the authored fixed name are preserved by the
original native comparison. This uses the actual fixed-data field. -/
private theorem constantFixedComparison_vector
    (name : FixedNames spec spec.shape rfl v)
    (x : Fin (rankAtShape spec spec.shape rfl v (fixedSort spec spec.shape rfl v name)) → K) :
    externalEndpointPointEquiv (fun _ : I => spec) spec.shape (fun _ => rfl) (D := D) (E := E) v (γ.vertexIso v) K
        ⟨fixedSort spec spec.shape rfl v name, x⟩ =
      ⟨fixedSort spec spec.shape rfl v name, x⟩ := by
  obtain ⟨i, D⟩ := D
  obtain ⟨j, E⟩ := E
  have sameIndex : j = i := Subsingleton.elim j i
  subst j
  let pin : ((OriginalDiagramIndex.nativeData (R := R) T).fixed.labels K v).obj i := ⟨name, x⟩
  have keep := γ.fixed K v pin
  have identity : γ.index = 𝟙 i := thin i γ.index
  rw [identity, CategoryTheory.Functor.map_id] at keep
  rw [externalEndpointPointEquiv_apply]
  let src := originalPointEquiv spec spec.shape rfl K D v
  let tgt := originalPointEquiv spec spec.shape rfl K E v
  apply tgt.injective
  change tgt (tgt.symm (PolynomialIndexedPoints.map K (γ.vertexIso v).hom (src _))) = tgt _
  rw [Equiv.apply_symm_apply]
  change PolynomialIndexedPoints.map K (γ.vertexIso v).hom
    ((OriginalDiagramIndex.nativeData (R := R) T).fixed.point i D K v pin) =
      (OriginalDiagramIndex.nativeData (R := R) T).fixed.point i E K v pin
  exact keep

include thin in
/-- The actual comparison fixes the chosen parameter basis vector
and preserves its coordinate function on all state values. -/
theorem constantFixedComparison_probe
    (name : FixedNames spec spec.shape rfl v)
    (j : Fin (rankAtShape spec spec.shape rfl v (fixedSort spec spec.shape rfl v name))) :
    let e := (⟨fixedSort spec spec.shape rfl v name, j⟩ :
      Σ s, Fin (rankAtShape spec spec.shape rfl v s))
    let g := externalEndpointPointEquiv (fun _ : I => spec) spec.shape (fun _ => rfl) (D := D) (E := E) v (γ.vertexIso v) K
    g (endpointProbeBasis K e) = endpointProbeBasis K e ∧
      ∀ p, endpointProbeCoordinate K e (g p) = endpointProbeCoordinate K e p := by
  dsimp only
  refine ⟨constantFixedComparison_vector spec T v γ thin K name _, ?_⟩
  exact endpointProbeCoordinate_of_fixed K _ _
    (constantFixedComparison_sort spec T v γ thin K)
    (constantFixedComparison_vector spec T v γ thin K name)

variable (edge : spec.shape.Edge) (side : EndpointChoice)
  (target : IndexedSemanticDiagram (fun _ : I => spec) (R := R))

include thin in
/-- Both authored diagonal entries are invariant on every original
native comparison, using the fixed names at the chosen singleton vertex. -/
theorem constantFixedEndpointTwoEntry_comparison
    (name : FixedNames spec spec.shape rfl (selectedVertex spec.shape edge side))
    (j : Fin (rankAtShape spec spec.shape rfl (selectedVertex spec.shape edge side)
      (fixedSort spec spec.shape rfl (selectedVertex spec.shape edge side) name))) :
    letI := indexedSemanticGroupoid (R := R) (fun _ : I => spec) spec.shape (fun _ => rfl) T
    let vertex := selectedVertex spec.shape edge side
    let e := (⟨fixedSort spec spec.shape rfl vertex name, j⟩ :
      Σ s, Fin (rankAtShape spec spec.shape rfl vertex s))
    let probes := fixedEndpointTwoEntryProbes (S := R) spec vertex (Sigma.fst target) e
    let endpoint := FinitePolynomialConditional.endpoint (R := R) (fun _ : I => spec)
      spec.shape (fun _ => rfl) T edge side
    ∀ {x y : EndpointFiber endpoint (endpoint.obj target)} (_f : x ⟶ y),
      fixedEndpointProbeValue T edge side target (K := K) probes x =
        fixedEndpointProbeValue T edge side target (K := K) probes y := by
  letI := indexedSemanticGroupoid (R := R) (fun _ : I => spec) spec.shape (fun _ => rfl) T
  dsimp only
  intro x y f
  let vertex := selectedVertex spec.shape edge side
  let e : Σ s, Fin (rankAtShape spec spec.shape rfl vertex s) :=
    ⟨fixedSort spec spec.shape rfl vertex name, j⟩
  let a := externalEndpointPointEquiv (fun _ : I => spec) spec.shape (fun _ => rfl) vertex
    (fixedEndpointAlphaAtShape (fun _ : I => spec) spec.shape (fun _ => rfl) T edge side target x) K
  let b := externalEndpointPointEquiv (fun _ : I => spec) spec.shape (fun _ => rfl) vertex
    (fixedEndpointAlphaAtShape (fun _ : I => spec) spec.shape (fun _ => rfl) T edge side target y) K
  let g := externalEndpointPointEquiv (fun _ : I => spec) spec.shape (fun _ => rfl)
    (D := x.fst) (E := y.fst) vertex (f.fst.vertexIso vertex) K
  have triangle (p : Σ s, Fin (rankAtShape spec spec.shape rfl vertex s) → K) :
      b (g p) = a p :=
    externalEndpointPointEquiv_triangle (fun _ : I => spec) spec.shape (fun _ => rfl)
      (D := x.fst) (D' := y.fst) (E := target) vertex _ _ _
      (fixedEndpointAlphaAtShape_comparison (fun _ : I => spec) spec.shape (fun _ => rfl) T edge side target f) K p
  have fixed := constantFixedComparison_probe spec T vertex f.fst thin K name j
  have values := endpointProbeValues_of_comparison a b g triangle
    (endpointProbeBasis K e) (endpointProbeBasis K e) (endpointProbeBasis K e)
    (endpointProbeCoordinate K e) (endpointProbeCoordinate K e) (endpointProbeCoordinate K e)
    fixed.1 fixed.2
  rw [fixedEndpointProbeValue_formula, fixedEndpointProbeValue_formula]
  funext l
  by_cases h : l = 0
  · simpa only [IndexedEndpointPolynomialProbes.value, fixedEndpointTwoEntryProbes, if_pos h,
      MvPolynomial.eval₂_X, endpointProbeValues, IndexedEndpointPolynomialProbes.forwardProbe]
      using values.1
  · simpa only [IndexedEndpointPolynomialProbes.value, fixedEndpointTwoEntryProbes, if_neg h,
      MvPolynomial.eval₂_X, endpointProbeValues, IndexedEndpointPolynomialProbes.reverseProbe]
      using values.2

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
