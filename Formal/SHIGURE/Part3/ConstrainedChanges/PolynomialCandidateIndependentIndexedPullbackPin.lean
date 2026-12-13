import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPullbackExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentPullbackFixedPin
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPinValues
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinPullback

/-! # Original named column values on the same pulled native diagram -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateIndependent.IndependentMarkedDiagram
open PolynomialCandidateNativePins PolynomialCandidatePointPairwise.RawPairwiseGL

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {S : FiniteDiagramPresentation.{u}} (same : P.shape = S)
    {T U : Over (Spec (.of k))} (f : U ⟶ T) (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations)

/-- Pull the original relation proof along the coefficient map to define pins on the new quotient
diagram in Theorem 8.6. -/
private abbrev pulledLaw := A.pullbackOriginalRelations f law
/-- Pass to the common quotient vertex where the original and pulled columns of Theorem 8.6 are
compared. -/
private abbrev vertex (v : S.Vertex) := (Quotient.functor S.NamedRelation).obj v
/-- Evaluate the execution comparison at the chosen vertex to map a pulled point into the new
diagram in Theorem 8.6. -/
private abbrev compareAt (v : S.Vertex) :=
  (independentPulledExecutionIso same f A law).hom.app (vertex v)

/-- Reduce transport of a point along object equality to the functor identity law for the pin
comparison of Theorem 8.6. -/
private theorem map_eqToHom_point {C : Type*} [Category C] (F : C ⥤ Type u)
    {B B' : C} (h : B = B') (p : F.obj B) : HEq (F.map (eqToHom h) p) p := by
  cases h
  rw [eqToHom_refl, F.map_id]
  rfl

/-- The whole bounded-model comparison simply transports an already
pulled column to the same carrier of the original pulled record. -/
theorem independentPulledExecutionIso_pin_of_heq (v : S.Vertex) (n : ℕ)
    (p : Points (Marked.freeModuleSheaf T.left n) ((independentDiagramAtShape same A law).obj (vertex v)))
    (q : Points (Marked.freeModuleSheaf U.left n)
      ((independentDiagramAtShape same (A.pullback f) (pulledLaw f A law)).obj (vertex v)))
    (h : HEq (pullbackPoint f.left n p) q) :
    map (Marked.freeModuleSheaf U.left n) (compareAt same f A law v) (pullbackPoint f.left n p) = q := by
  obtain ⟨eq, readout⟩ := independentPulledExecutionIso_component_eqToIso same f A law v
  have fix : compareAt same f A law v = eqToHom eq := congrArg Iso.hom readout
  rw [fix]
  exact eq_of_heq ((map_eqToHom_point (functor (Marked.freeModuleSheaf U.left n)) eq
    (pullbackPoint f.left n p)).trans h)

/-- Actual coefficient transport of the original shared source column. -/
theorem independentSharedSourcePin_pullback_heq (v : S.Vertex) (p : SharedSourceNames P S same v) :
    HEq (pullbackPoint f.left _ (independentSharedSourcePin same A law v p))
      (independentSharedSourcePin same (A.pullback f) (pulledLaw f A law) v p) := by
  cases same
  rfl

/-- Actual coefficient transport of the original shared target column. -/
theorem independentSharedTargetPin_pullback_heq (v : S.Vertex) (p : SharedTargetNames P S same v) :
    HEq (pullbackPoint f.left _ (independentSharedTargetPin same A law v p))
      (independentSharedTargetPin same (A.pullback f) (pulledLaw f A law) v p) := by
  cases same
  rfl

/-- Commute the given rank cast with column pullback to identify the fixed pin after coefficient
change in Theorem 8.6. -/
private theorem pullFreeColumn_rank {X Y : Scheme.{u}} (g : Y ⟶ X) {n m : ℕ}
    (w : n = m) {M : X.Modules} (p : Marked.freeModuleSheaf X n ⟶ M) :
    pullFreeColumn g ((freeRankIso X w).hom ≫ p) =
      (freeRankIso Y w).hom ≫ pullFreeColumn g p := by
  cases w
  simp only [freeRankIso, eqToIso_refl, Iso.refl_symm, Iso.refl_hom, Category.id_comp]

/-- Actual coefficient transport of every separately named fixed
identification, with the same prescribed normalization of its arity. -/
theorem independentFixedPin_pullback_heq (v : S.Vertex) (p : FixedNames P S same v) :
    HEq (pullbackPoint f.left _ (independentFixedPin same A law v p))
      (independentFixedPin same (A.pullback f) (pulledLaw f A law) v p) := by
  cases same
  rcases p with ⟨⟨b, atVertex⟩, s⟩
  subst v
  apply heq_of_eq
  let r := (P.fixedRanks b s).symm
  let a := (originalFixedFrame (P := P) (T := T) b s).hom ≫ ((A.fixedMark b).onSort s).hom
  let a' := (originalFixedFrame (P := P) (T := U) b s).hom ≫ (((A.pullback f).fixedMark b).onSort s).hom
  change (⟨(P.fixedNames b).val.onSort s, pullFreeColumn f.left ((freeRankIso T.left r).hom ≫ a)⟩ :
    Points (Marked.freeModuleSheaf U.left (P.rank (P.fixedVertex b) ((P.fixedNames b).val.onSort s)))
      ((A.pullback f).originalVertex (P.fixedVertex b))) =
      ⟨(P.fixedNames b).val.onSort s, (freeRankIso U.left r).hom ≫ a'⟩
  have readout : a' = pullFreeColumn f.left a := A.pullbackFixedPin f b s
  rw [pullFreeColumn_rank, ← readout]

/-- Actual coefficient transport of the original named parameter. -/
theorem independentParameterPin_pullback_heq (v : S.Vertex) (p : ParameterNames P S same v) :
    HEq (pullbackPoint f.left 1 (independentParameterPin same A law v p))
      (independentParameterPin same (A.pullback f) (pulledLaw f A law) v p) := by
  cases same
  rcases p with ⟨p, atVertex⟩
  subst v
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
