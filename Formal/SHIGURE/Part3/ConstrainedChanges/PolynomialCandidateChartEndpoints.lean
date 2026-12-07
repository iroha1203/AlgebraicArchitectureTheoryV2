import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartMorphisms
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode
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


local notation "Aₙ" => sourceObject (d := d) (A := A) (source := source)
local notation "Bₙ" => targetObject (e := e) (B := B) (target := target)
local notation "Bₐ" => Functor.obj (interpretationPullbackFunctor a) Bₙ
local notation "rₐ" => interpretedRanks (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (ranks := ranks)
local notation "Bₘ" => (Sigma.mk m (modelAtRank Bₐ m rₐ) : NaturalModels R S)
local notation "Basis" => ModelBasisComparison (Aₙ).2 (modelAtRank Bₐ m rₐ)

/-- Read a raw original module family by the two existing public point
classifiers at the same original point. No primitive preservation is needed. -/
private theorem raw_carrier_value {sig tau : Signature.{u}}
    (l : sig.SortType → ℕ) (r : tau.SortType → ℕ)
    (E : sig.SortType → (Spec (.of R)).Modules) (F : tau.SortType → (Spec (.of R)).Modules)
    (ef : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (l s) ≅ E s)
    (ff : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (r t) ≅ F t)
    (f : sig.SortType → tau.SortType) (H : ∀ s, E s ⟶ F (f s))
    (K : Type u) [CommRing K] [Algebra R K] (s : sig.SortType) (x : Fin (l s) → K) :
    (specFreeChartCarrierNaturalsEquiv l r E F ef ff f H).app K s x =
      (freeChartLinearMapMatrixEquiv (ef s) (ff (f s)) (H s)).map
        ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ x := by
  letI : Algebra Γ(Spec (.of R), ⊤) K := Algebra.compHom K
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  obtain ⟨point, rfl⟩ := (freeChartCarrierPointEquiv l E ef K s).surjective x
  exact (specFreeChartCarrierNaturalsEquiv_point l r E F ef ff f H K s point).trans
    (freeChartLinearMapMatrix_point l r E F ef ff s (f s) (H s) K point)

/-- The normalized raw classifier is the original raw classifier followed
by the prescribed output rank cast, for every original module family. -/
private theorem normalized_carrier_value
    (H : ∀ s, A.str.carrier s ⟶ B.str.carrier (a.onSort s))
    (K : Type u) [CommRing K] [Algebra R K] (s : S.signature.SortType) (x : Fin (m s) → K) :
    (specFreeChartCarrierNaturalsEquiv m m A.str.carrier (fun s => B.str.carrier (a.onSort s))
      source (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks)) id H).app K s x =
      cast (congrArg (fun r => Fin r → K) (ranks s))
        ((specFreeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier
          source target a.onSort H).app K s x) := by
  rw [raw_carrier_value]
  funext j
  rw [rankCast_value (ranks s), raw_carrier_value]
  simp only [id_eq, Matrix.mulVec, dotProduct, Matrix.map_apply, RingHom.comp_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun z => algebraMap R K
    ((Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv z) * x k)
      (matrix_rankCast (ranks s) (source s) (target (a.onSort s)) (H s) j k)

/-- An arbitrary independent primitive-preserving full GL is extended by
the existing native endpoint classifier, including its original inverse. -/
def ofBasisState (G : Basis) : Aₙ ≅ Bₐ :=
  (nativeAtRankIsoEquiv rₐ).symm G.toNative

/-- The classifier's unit reads the full original GL as the normalized
forward native Hom. This is a consequence of its existing inverse law. -/
private theorem ofBasisState_normalized (G : Basis)
    (K : Type u) [CommRing K] [Algebra R K] (s : S.signature.SortType) (x : Fin (m s) → K) :
    ((ofBasisState (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
        (a := a) (ranks := ranks) G).hom ≫ eqToHom (modelAtRank_sigma Bₐ m rₐ).symm).val.app K s x =
      G.matrices.natural.app K s x := by
  have recovered := (nativeAtRankIsoEquiv rₐ).apply_symm_apply G.toNative
  exact congrArg (fun F : NaturalLinearModelIso (Aₙ).2 (modelAtRank Bₐ m rₐ) =>
    F.hom.app K s x) recovered

/-- The existing all-H inverse reconstructs an original sheaf change from
that arbitrary full GL; its primitive preservation is generated internally. -/
def ofBasisChange (G : Basis) : SheafPolynomialChange a A B :=
  (specFreeChartChangeEquiv d e A B source target a).symm
    ((naturalChangeHomEquiv a (Aₙ).2 (Bₙ).2).symm
      (ofBasisState (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
        (a := a) (ranks := ranks) G).hom)

/-- Both existing all-H inverse laws recover the whole original natural
state, before comparing its raw carrier components. -/
private theorem ofBasisChange_value (G : Basis) :
    (specFreeChartChangeEquiv d e A B source target a
      (ofBasisChange (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
        (a := a) (ranks := ranks) G)).val =
      (ofBasisState (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
        (a := a) (ranks := ranks) G).hom.val := by
  rw [ofBasisChange, Equiv.apply_symm_apply]
  rfl

/-- Normalizing the raw reconstructed carrier family recovers every entry
of the independently supplied GL on every coefficient algebra. -/
private theorem ofBasisChange_normalized (G : Basis) :
    specFreeChartCarrierNaturalsEquiv m m A.str.carrier (fun s => B.str.carrier (a.onSort s))
      source (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks)) id
      (ofBasisChange (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
        (a := a) (ranks := ranks) G).onSort = G.matrices.natural := by
  apply NaturalLinearStateFamily.ext
  intro K _ _ s x
  rw [normalized_carrier_value]
  have original := specFreeChartChangeEquiv_carriers d e A B source target a
    (ofBasisChange (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
      (a := a) (ranks := ranks) G)
  rw [← original, ofBasisChange_value]
  exact (homAtRank_value rₐ
    (ofBasisState (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
      (a := a) (ranks := ranks) G).hom K s x).symm.trans
    (ofBasisState_normalized (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
      (a := a) (ranks := ranks) G K s x)

/-- The inverse full-GL classifier supplies the whole original sheaf
carrier isomorphisms. The actual all-H inverse supplies their primitive
preservation, with equality proved by the raw family classifier. -/
def ofBasis (G : Basis) : SheafPolynomialEndpointIso a A B where
  onSort := (specFreeChartCarrierIsoBasisEquiv m A.str.carrier
    (fun s => B.str.carrier (a.onSort s)) source
    (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks))).symm G.matrices
  preserves := by
    let carrier := (specFreeChartCarrierIsoBasisEquiv m A.str.carrier
      (fun s => B.str.carrier (a.onSort s)) source
      (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks))).symm G.matrices
    have readout := specFreeChartCarrierIsoBasisEquiv_natural m A.str.carrier
      (fun s => B.str.carrier (a.onSort s)) source
      (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks)) carrier
    have recovered := (specFreeChartCarrierIsoBasisEquiv m A.str.carrier
      (fun s => B.str.carrier (a.onSort s)) source
      (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks))).apply_symm_apply G.matrices
    have equal := readout.symm.trans (congrArg PolynomialBasisFamily.natural recovered)
    have arrows := (specFreeChartCarrierNaturalsEquiv m m A.str.carrier
      (fun s => B.str.carrier (a.onSort s)) source
      (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks)) id).injective
      (equal.trans (ofBasisChange_normalized (d := d) (e := e) (A := A) (B := B) (source := source)
        (target := target) (a := a) (ranks := ranks) G).symm)
    change SheafPolynomialPreserves a A B (fun s => (carrier s).hom)
    rw [arrows]
    exact (ofBasisChange (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
      (a := a) (ranks := ranks) G).preserves

/-- All original endpoint data and all independent preserving full GL data
occur exactly once. The two inverse laws are the existing carrier classifier
laws; no completed native endpoint is an input to either construction. -/
def basisEquiv : SheafPolynomialEndpointIso a A B ≃ Basis where
  toFun c := basis (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
    (a := a) (ranks := ranks) (c := c)
  invFun G := ofBasis (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
    (a := a) (ranks := ranks) G
  left_inv c := by
    apply SheafPolynomialEndpointIso.ext
    change (specFreeChartCarrierIsoBasisEquiv m A.str.carrier
      (fun s => B.str.carrier (a.onSort s)) source
      (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks))).symm
      ((specFreeChartCarrierIsoBasisEquiv m A.str.carrier
        (fun s => B.str.carrier (a.onSort s)) source
        (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks))) c.onSort) = c.onSort
    exact Equiv.symm_apply_apply _ _
  right_inv G := by
    apply ModelBasisComparison.ext
    change (specFreeChartCarrierIsoBasisEquiv m A.str.carrier
      (fun s => B.str.carrier (a.onSort s)) source
      (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks)))
        ((specFreeChartCarrierIsoBasisEquiv m A.str.carrier
          (fun s => B.str.carrier (a.onSort s)) source
          (targetFrame (e := e) (B := B) (target := target) (a := a) (ranks := ranks))).symm G.matrices) = G.matrices
    exact Equiv.apply_symm_apply _ _

/-- All arbitrary native interpreted state isomorphisms and all original
C2 endpoints are equivalent, using the established GL and rank classifiers. -/
def stateIsoEquiv : SheafPolynomialEndpointIso a A B ≃ (Aₙ ≅ Bₐ) :=
  (basisEquiv (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
    (a := a) (ranks := ranks)).trans
      ((naturalModelBasisEquiv _ _).symm.trans (nativeAtRankIsoEquiv rₐ).symm)

/-- The full equivalence uses precisely the already constructed forward
native state producer, not another native endpoint choice. -/
theorem stateIsoEquiv_apply :
    stateIsoEquiv (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
      (a := a) (ranks := ranks) c =
    stateIso (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
      (a := a) (ranks := ranks) (c := c) := rfl

/-- Whole native extension and original reading recover every original
endpoint, including all its inverse module maps and primitive graphs. -/
theorem stateIsoEquiv_original_recovery :
    (stateIsoEquiv (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
      (a := a) (ranks := ranks)).symm
      (stateIsoEquiv (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
        (a := a) (ranks := ranks) c) = c := Equiv.symm_apply_apply _ _

/-- In the other direction every independent native state isomorphism,
including its inverse, is recovered in the same original interpretation fiber. -/
theorem stateIsoEquiv_native_recovery (f : Aₙ ≅ Bₐ) :
    stateIsoEquiv (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
      (a := a) (ranks := ranks)
      ((stateIsoEquiv (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
        (a := a) (ranks := ranks)).symm f) = f := Equiv.apply_symm_apply _ _

/-- The constructed native state has exactly the original all-H forward
map. Cancellation is performed at the fixed original rank normalization. -/
theorem stateIso_hom :
    (stateIso (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
      (a := a) (ranks := ranks) (c := c)).hom =
    rawState (d := d) (e := e) (A := A) (B := B) (source := source) (target := target) (a := a) (c := c) := by
  let N : Bₘ ≅ Bₐ := eqToIso (modelAtRank_sigma Bₐ m rₐ)
  apply (cancel_mono N.inv).1
  change ((naturalModelCategoryIso (basis (d := d) (e := e) (A := A) (B := B) (source := source)
      (target := target) (a := a) (ranks := ranks) (c := c)).toNative).hom ≫ N.hom) ≫ N.inv = _
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply NaturalModels.hom_ext
  intro K _ _ s x
  exact (normalizedState_value (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
    (a := a) (ranks := ranks) (c := c) K s x).symm

/-- Applying the existing all-H inverse to that generated state recovers
the entire original C2 forward Hom, not just its scalar evaluations. -/
theorem original_forward_recovery :
    (specFramedModeHomEquiv d e A B source target a).symm
      (stateIso (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
        (a := a) (ranks := ranks) (c := c)).hom = (endpointModeIsoEquiv a A B c).hom := by
  rw [stateIso_hom]
  exact Equiv.symm_apply_apply _ _

/-- The same equivalence covers every whole native vertex Iso over the
original alpha, keeping the representative equality as an actual row transport. -/
def wholeIsoEquiv (α : S ≅ T) (ha : Theory.ofInterpretation a = α.hom) :
    SheafPolynomialEndpointIso a A B ≃
      {f : (⟨⟨S, inferInstance, inferInstance⟩, Aₙ⟩ : TotalCategory (polynomialTotalSemantics R)) ≅
          ⟨⟨T, inferInstance, inferInstance⟩, Bₙ⟩ //
        (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso f =
          ObjectProperty.isoMk _ α} := by
  let transport := eqToIso (congrArg (fun f : S ⟶ T =>
    (PolynomialTheory.modelPullback
      (ObjectProperty.homMk f : (⟨S, inferInstance, inferInstance⟩ : PolynomialTheory) ⟶
        ⟨T, inferInstance, inferInstance⟩)).obj Bₙ) ha)
  let retype : (Aₙ ≅ Bₐ) ≃
      ((⟨⟨S, inferInstance, inferInstance⟩, Aₙ⟩ : TotalCategory (polynomialTotalSemantics R)).fiber ≅
        (((polynomialTotalSemantics R).map (ObjectProperty.isoMk _ α).hom.op.toLoc).toFunctor.obj
          (⟨⟨T, inferInstance, inferInstance⟩, Bₙ⟩ : TotalCategory (polynomialTotalSemantics R)).fiber)) := {
    toFun := fun z => z ≪≫ transport
    invFun := fun z => z ≪≫ transport.symm
    left_inv := fun z => by simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    right_inv := fun z => by simp only [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl] }
  exact (stateIsoEquiv (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
    (a := a) (ranks := ranks)).trans (retype.trans (fixedTheoryEndpointEquiv
      (X := (⟨⟨S, inferInstance, inferInstance⟩, Aₙ⟩ : TotalCategory (polynomialTotalSemantics R)))
      (Y := (⟨⟨T, inferInstance, inferInstance⟩, Bₙ⟩ : TotalCategory (polynomialTotalSemantics R)))
      (ObjectProperty.isoMk _ α)).symm)

/-- The independent whole-vertex equivalence uses the identical original
forward endpoint, with the same alpha and full state inverse. -/
theorem wholeIsoEquiv_apply (α : S ≅ T) (ha : Theory.ofInterpretation a = α.hom) :
    (wholeIsoEquiv (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
      (a := a) (ranks := ranks) α ha c).val =
      (endpoint (d := d) (e := e) (A := A) (B := B) (source := source) (target := target)
        (a := a) (ranks := ranks) (c := c) α ha).toIso := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateChartEndpoints
