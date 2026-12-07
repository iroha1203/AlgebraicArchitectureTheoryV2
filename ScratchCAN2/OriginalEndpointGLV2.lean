import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartMorphisms
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels

/-! # Original arbitrary-theory endpoints through the existing GL classifier

The original interpretation and prescribed rank correspondence determine
only a target-frame rank cast. C2 supplies the original endpoint; G3 supplies
the all-H natural state and full carrier GL. ModelBasisComparison.ofHom
supplies primitive preservation, and nativeAtRankIsoEquiv supplies the full
state inverse. No completed natural endpoint or inverse preservation is input.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateChartEndpoints
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges PolynomialTotalTerminals PolynomialIndexedEndpointMatrices
open scoped Matrix

/-- A prescribed finite-rank equality reindexes only the target matrix row.
All module objects and maps remain independent while equality is eliminated. -/
private theorem matrix_rankCast {X : Scheme.{u}} {E F : X.Modules} {l m n : ℕ}
    (same : n = m)
    (source : RealizationFamilies.Marked.freeModuleSheaf X l ≅ E)
    (target : RealizationFamilies.Marked.freeModuleSheaf X n ≅ F) (H : E ⟶ F)
    (j : Fin m) (k : Fin l) :
    freeChartLinearMapMatrixEquiv source
        (eqToIso (congrArg (RealizationFamilies.Marked.freeModuleSheaf X) same.symm) ≪≫ target) H j k =
      freeChartLinearMapMatrixEquiv source target H (Fin.cast same.symm j) k := by
  cases same
  simp only [eqToIso_refl, Iso.refl_trans, Fin.cast_refl]
  rfl

/-- Evaluation of an original finite-coordinate equality transport uses its
original Fin cast, before actual model or frame data are inserted. -/
private theorem rankCast_value {m n : ℕ} (same : n = m) {K : Type u}
    (x : Fin n → K) (j : Fin m) :
    cast (congrArg (fun r => Fin r → K) same) x j = x (Fin.cast same.symm j) := by
  cases same
  rfl

/-- Rank normalization of an original native Hom reads the same original
state followed by the prescribed rank cast. All model objects are fvars. -/
private theorem homAtRank_value {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {A B : NaturalModels R T} (same : B.1 = A.1) (h : A ⟶ B)
    (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
    (x : Fin (A.1 s) → K) :
    (h ≫ eqToHom (modelAtRank_sigma B A.1 same).symm).val.app K s x =
      cast (congrArg (fun r => Fin r → K) (congrFun same s)) (h.val.app K s x) := by
  rcases A with ⟨m, A⟩
  rcases B with ⟨n, B⟩
  cases same
  rfl

variable {R : Type u} [CommRing R] {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
  (A : SheafPolynomialModel (Spec (.of R)) S m d.toSheaf)
  (B : SheafPolynomialModel (Spec (.of R)) T n e.toSheaf)
  (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
  (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t)
  (a : Interpretation S T) (ranks : ∀ s, n (a.onSort s) = m s)
  (c : SheafPolynomialEndpointIso a A B)

/-- The target frame is reindexed by the original interpretation and the
original supplied rank correspondence; no rank is inferred from invertibility. -/
def targetFrame (s : S.signature.SortType) :
    RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ B.str.carrier (a.onSort s) :=
  eqToIso (congrArg (RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R))) (ranks s).symm) ≪≫
    target (a.onSort s)

/-- Full GL, with its inverse, is extracted once from the original C2 carrier
isomorphisms using the existing scalar-normalized G3 carrier classifier. -/
def matrices : PolynomialBasisFamily R m :=
  specFreeChartCarrierIsoBasisEquiv m A.str.carrier (fun s => B.str.carrier (a.onSort s))
    source (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks)) c.onSort

/-- Each extracted entry is the same original framed sheaf matrix entry,
normalized by the existing Gamma-Spec ring isomorphism. -/
theorem matrices_entry (s : S.signature.SortType) (j k : Fin (m s)) :
    matrices (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c) s j k =
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
        (freeChartLinearMapMatrixEquiv (source s) (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks) s)
          (c.onSort s).hom j k) := by
  change (PolynomialBasisFamily.mapRing (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
    (freeChartCarrierIsoBasisEquiv m A.str.carrier (fun s => B.str.carrier (a.onSort s))
      source (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks)) c.onSort)).matrices s j k = _
  rw [PolynomialBasisFamily.mapRing_matrices, freeChartCarrierIsoBasisEquiv_matrices]
  rfl

/-- On all coefficient algebras, the full GL reads exactly the original
primitive-preserving natural state, with only the prescribed output rank cast. -/
theorem matrices_value (K : Type u) [CommRing K] [Algebra R K]
    (s : S.signature.SortType) (x : Fin (m s) → K) :
    (matrices (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c)).natural.app K s x =
      cast (congrArg (fun r => Fin r → K) (ranks s))
        ((specFreeChartChangeEquiv d e A B source target a c.toChange).val.app K s x) := by
  funext j
  rw [PolynomialBasisFamily.natural_app, rankCast_value (ranks s),
    PolynomialCandidateChartMorphisms.change_value d e A B source target a c.toChange K s x]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, RingHom.comp_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [matrices_entry]
  exact congrArg (fun z => algebraMap R K
    ((Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv z) * x k)
      (matrix_rankCast (ranks s) (source s) (target (a.onSort s)) (c.onSort s).hom j k)

/-- The natural source object is the same model in the same original frame. -/
abbrev sourceObject : NaturalModels R S := ⟨m, A.toSpecNaturalModel d source⟩

/-- The natural target object retains its original independent theory and rank. -/
abbrev targetObject : NaturalModels R T := ⟨n, B.toSpecNaturalModel e target⟩

/-- G3 transports the original endpoint's forward state as an actual
interpreted natural-model Hom, before any GL preservation proof is formed. -/
def rawState : sourceObject (d := d) (A := A) (source := source) ⟶
    (interpretationPullbackFunctor a).obj (targetObject (e := e) (B := B) (target := target)) :=
  specFramedModeHomEquiv d e A B source target a (endpointModeIsoEquiv a A B c).hom

/-- The original all-H natural family is unchanged by the native Hom producer. -/
theorem rawState_value :
    (rawState (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (c := c)).val =
      (specFreeChartChangeEquiv d e A B source target a c.toChange).val := by
  rw [rawState, specFramedModeHomEquiv_val, specFreeChartChangeEquiv_carriers]
  rfl

/-- The original rank correspondence normalizes the interpreted target row. -/
private theorem interpretedRanks (ranks : ∀ s, n (a.onSort s) = m s) :
    ((interpretationPullbackFunctor a).obj (targetObject (e := e) (B := B) (target := target))).1 =
      (sourceObject (d := d) (A := A) (source := source)).1 := funext ranks

/-- This is the same original native state at the original prescribed rank;
the equality arrow only transports its target model object. -/
def normalizedState : sourceObject (d := d) (A := A) (source := source) ⟶
    (⟨m, modelAtRank ((interpretationPullbackFunctor a).obj (targetObject (e := e) (B := B) (target := target))) m
      (interpretedRanks (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks))⟩ : NaturalModels R S) :=
  rawState (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (c := c) ≫ eqToHom
    (modelAtRank_sigma ((interpretationPullbackFunctor a).obj (targetObject (e := e) (B := B) (target := target))) m
      (interpretedRanks (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks))).symm

/-- The original actual Hom and the extracted full GL have exactly the same
all-algebra values; this discharges the existing ofHom classifier input. -/
theorem normalizedState_value (K : Type u) [CommRing K] [Algebra R K]
    (s : S.signature.SortType) (x : Fin (m s) → K) :
    (normalizedState (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c)).val.app K s x =
      (matrices (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c)).natural.app K s x := by
  rw [normalizedState, homAtRank_value, rawState_value]
  exact (matrices_value (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c) K s x).symm

/-- Existing ofHom derives all original primitive equations from that same
actual Hom; no primitive-preservation certificate is supplied externally. -/
def basis : ModelBasisComparison (sourceObject (d := d) (A := A) (source := source)).2
    (modelAtRank ((interpretationPullbackFunctor a).obj (targetObject (e := e) (B := B) (target := target))) m
      (interpretedRanks (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks))) :=
  ModelBasisComparison.ofHom (normalizedState (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c))
    (matrices (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c))
    (normalizedState_value (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c))

/-- The established inverse endpoint classifier generates the entire native
state isomorphism and its inverse from the original full GL. -/
def stateIso : sourceObject (d := d) (A := A) (source := source) ≅
    (interpretationPullbackFunctor a).obj (targetObject (e := e) (B := B) (target := target)) :=
  (nativeAtRankIsoEquiv (interpretedRanks (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks))).symm
    (basis (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c)).toNative

/-- Classifying the generated whole native state recovers its entire
original GL basis comparison, including the independent inverse family. -/
theorem stateIso_basis_recovery :
    naturalModelBasisEquiv _ _
      ((nativeAtRankIsoEquiv (interpretedRanks (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks)))
        (stateIso (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c))) = basis (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c) := by
  rw [stateIso, Equiv.apply_symm_apply]
  exact ModelBasisComparison.ofNative_toNative _

/-- Reuse the generated state in the original quotient-theory alpha fiber.
The original representative equality only retargets the existing pullback. -/
def endpoint (α : S ≅ T) (ha : Theory.ofInterpretation a = α.hom) :
    TotalEndpointIso (polynomialTotalSemantics R)
      ⟨⟨S, inferInstance, inferInstance⟩, sourceObject (d := d) (A := A) (source := source)⟩
      ⟨⟨T, inferInstance, inferInstance⟩, targetObject (e := e) (B := B) (target := target)⟩ := by
  let transport := eqToIso (congrArg (fun f : S ⟶ T =>
    (PolynomialTheory.modelPullback
      (ObjectProperty.homMk f : (⟨S, inferInstance, inferInstance⟩ : PolynomialTheory) ⟶
        ⟨T, inferInstance, inferInstance⟩)).obj (targetObject (e := e) (B := B) (target := target))) ha)
  exact ⟨ObjectProperty.isoMk _ α, stateIso (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c) ≪≫ transport⟩

/-- The original theory isomorphism is retained literally by the final
whole endpoint; no identity-theory specialization is made. -/
theorem endpoint_theory (α : S ≅ T) (ha : Theory.ofInterpretation a = α.hom) :
    (endpoint (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks) (c := c) α ha).theoryIso = ObjectProperty.isoMk _ α := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateChartEndpoints
