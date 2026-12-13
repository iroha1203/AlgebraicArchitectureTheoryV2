import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedWholeFiber
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedMarkedExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentPinMatch
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalIndexedPins

/-! # The literal pins of each original independent indexed comparison -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))} {O : I → Type w}
    (J : OriginalDiagramIndex P S same)
    (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})
    {i j : I} (φ : i ⟶ j) (D : O i) (E : O j)

local notation "A" => Subtype.val (read i D)
local notation "B" => Subtype.val (read j E)
local notation "lawA" => Subtype.property (read i D)
local notation "lawB" => Subtype.property (read j E)
local notation "shape" => Eq.trans (same i) (Eq.symm (same j))
local notation "rho" => PolynomialCandidateCommonShape.quiverOfEq shape
local notation "a" => originalIndexVertexInterpretation J.theory φ
local notation "alpha" => originalIndexVertexTheoryIso J.theory φ
local notation "ha" => originalIndexVertexInterpretation_arrow J.theory φ
local notation "hTarget" => independentIndexedTargetRelations (alignment := same) (i := i) B lawB

variable (z : (P i).shape.Vertex) (n : ℕ)
    (p : ((independentNamedPins J read).names n (vertexOfEq (same i) z)).obj i)

/-- Align the independently specified diagrams using the given shape equalities to compare named
positions in Definition 8.5. -/
private abbrev nativeDiagrams := ofIndependentDiagrams (alignment := same) read
/-- Locate the original source vertex on the common shape for the independent name action of
Definition 8.5. -/
private abbrev v := vertexOfEq (same i) z
/-- Use the rank of the independent name to fix one free domain for the pin equation of Definition
8.5. -/
private abbrev K := Marked.freeModuleSheaf T.left n
/-- Read the named map of Definition 8.5 from the independent source object at the aligned vertex.
-/
private abbrev sourcePin := (independentNamedPins J read).pin ⟨i, D⟩ n (v (same := same) z) p
/-- Read the independent target map at the name obtained by the chosen translation arrow of
Definition 8.5. -/
private abbrev targetPin :=
  (independentNamedPins J read).pin ⟨j, E⟩ n (v (same := same) z)
    (((independentNamedPins J read).names n (v (same := same) z)).map φ p)

/-- Use the source relation proof and shape alignment to recover the original vertex for the pin
equation of Definition 8.5. -/
private abbrev sourceShape := independentDiagramAtShape_vertex (same i) A lawA z
/-- Identify the aligned target vertex with its restriction to the source shape using the target
relations of Definition 8.5. -/
private abbrev targetShape := independentTargetVertex (alignment := same) (i := i) B lawB z
/-- Pass the source vertex to the quotient by the named relations of Definition 8.5 to evaluate both
executions there. -/
private abbrev atOriginal := (Quotient.functor (P i).shape.NamedRelation).obj z

/-- Transport the independent source pin along the vertex equality to express preservation on the
original execution in Definition 8.5. -/
private def sourceOriginal : Points (K (T := T) n) (((A).originalExecution lawA).obj (atOriginal z)) :=
  sourceShape (same := same) read D z ▸ sourcePin J read D z n p

/-- Move the translated name's map to the restricted target execution for the independent comparison
of Definition 8.5. -/
private def targetOriginal : Points (K (T := T) n) ((originalRestrictedExecution B rho hTarget).obj (atOriginal z)) :=
  targetShape (same := same) read E z ▸ targetPin J read φ E z n p

/-- Use compatibility of pin positions with the index action to match the original target sort with
the translated sort in Definition 8.5. -/
private theorem targetSort :
    (targetOriginal J read φ E z n p).1 = (a z).onSort (sourceOriginal J read D z n p).1 := by
  have source := pinPosition_transport (sourceShape (same := same) read D z)
    (independentDiagramAtShape_vertexTheory (same i) A lawA (v (same := same) z)) (sourcePin J read D z n p)
  have target := pinPosition_transport (targetShape (same := same) read E z)
    (independentDiagramAtShape_vertexTheory (same j) B lawB (v (same := same) z)) (targetPin J read φ E z n p)
  change normalizedPinPosition (N := nativeDiagrams (same := same) read) ⟨i, D⟩ (v (same := same) z) (sourcePin J read D z n p) =
    cast (congrArg SortType (originalTheory_atShape (P i) (same i) z).symm)
      (sourceOriginal J read D z n p).1 at source
  change normalizedPinPosition (N := nativeDiagrams (same := same) read) ⟨j, E⟩ (v (same := same) z) (targetPin J read φ E z n p) =
    cast (congrArg SortType (targetTheory_atShape (same := same) (j := j) z).symm)
      (targetOriginal J read φ E z n p).1 at target
  have sorted := independentNamedPins_respectsIndex J read ⟨i, D⟩ ⟨j, E⟩ φ n (v (same := same) z) p
  change Theory.sortMap (J.theory.map φ (v (same := same) z)).hom
      (normalizedPinPosition (N := nativeDiagrams (same := same) read) ⟨i, D⟩ (v (same := same) z) (sourcePin J read D z n p)) =
    normalizedPinPosition (N := nativeDiagrams (same := same) read) ⟨j, E⟩ (v (same := same) z) (targetPin J read φ E z n p) at sorted
  rw [originalIndexVertexInterpretation_onSort, ← source, sorted, target, cast_cast, cast_eq]

/-- The two module maps of the very same original name, using the actual
independent original values and their original index sort transport. -/
def independentCanonicalIndexedPin : IndependentOriginalPinMatch A B rho a where
  vertex := z
  sort := (sourceOriginal J read D z n p).1
  arity := n
  source := (sourceOriginal J read D z n p).2
  target := (targetOriginal J read φ E z n p).2 ≫
    eqToHom (congrArg ((B).model (comparedVertex (same := same) (j := j) z)).str.carrier
      (targetSort J read φ D E z n p))

/-- The exact original independent endpoint readout acts on a pin by its
actual translated module map. -/
private theorem independentPinAction (W : IndependentWholeAtIndex J.theory φ A B lawA lawB)
    (s : ((P i).signature z).SortType) (q : K (T := T) n ⟶ ((A).model z).str.carrier s) :
    map (K (T := T) n) (W.val.hom.app (atOriginal z)) ⟨s, q⟩ =
      ⟨(a z).onSort s, q ≫ ((readIndependentEndpoint A B lawA rho hTarget a alpha ha W z).onSort s).hom⟩ := by
  let model := (B).model (comparedVertex (same := same) (j := j) z)
  let endpoint := readIndependentEndpoint A B lawA rho hTarget a alpha ha W z
  have native := readIndependentEndpoint_spec A B lawA rho hTarget a alpha ha W z
  have forwards : (boundedModeEndpoint (a z) (alpha z) (ha z) ((A).model z) model endpoint).toHom =
      W.val.hom.app (atOriginal z) :=
    (congrArg (fun w => w.toHom) native).trans
      (totalEndpointIso_ofIso_toHom (sheafPolynomialDiagramSemantics T.left) (W.val.app (atOriginal z)))
  rw [← forwards]
  exact map_boundedModeEndpoint ((A).model z) model (a z) (alpha z) (ha z) endpoint s q

/-- The original module equation for any matched independent pin. -/
abbrev independentIndexedPinEquation (pin : IndependentOriginalPinMatch A B rho a)
    (W : IndependentWholeAtIndex J.theory φ A B lawA lawB) : Prop :=
  pin.source ≫ ((readIndependentEndpoint A B lawA rho hTarget a alpha ha W pin.vertex).onSort pin.sort).hom =
    pin.target

/-- Preservation of an original independently supplied pin by the native
indexed comparison is exactly its original module equation. -/
theorem independentCanonicalIndexedPin_iff
    (W : IndependentWholeAtIndex J.theory φ A B lawA lawB) :
    let pin := independentCanonicalIndexedPin J read φ D E z n p
    map (K (T := T) n)
        ((independentWholeAtIndexEquiv J.theory φ A B lawA lawB W).val.hom.app
          ((Quotient.functor S.NamedRelation).obj (v (same := same) z)))
        (sourcePin J read D z n p) = targetPin J read φ E z n p ↔
      independentIndexedPinEquation J read φ D E pin W := by
  let candidate := independentCanonicalIndexedPin J read φ D E z n p
  have sourceRestored : ((sourceShape (same := same) read D z).symm ▸
      (⟨candidate.sort, candidate.source⟩ : Points (K (T := T) n) _)) = sourcePin J read D z n p :=
    untransport_pin (sourceShape (same := same) read D z) (sourcePin J read D z n p)
  have targetExact : (⟨(a z).onSort candidate.sort, candidate.target⟩ : Points (K (T := T) n) _) =
      targetOriginal J read φ E z n p :=
    move_sort_pin (targetOriginal J read φ E z n p) _ (targetSort J read φ D E z n p)
  have targetRestored : ((targetShape (same := same) read E z).symm ▸
      (⟨(a z).onSort candidate.sort, candidate.target⟩ : Points (K (T := T) n) _)) = targetPin J read φ E z n p := by
    rw [targetExact]
    exact untransport_pin (targetShape (same := same) read E z) (targetPin J read φ E z n p)
  let whole := (independentWholeAtIndexEquiv J.theory φ A B lawA lawB W).val
  let common := (Quotient.functor S.NamedRelation).obj (v (same := same) z)
  have comparison := map_eq_iff_of_vertex_transport (K (T := T) n)
    (sourceShape (same := same) read D z) (targetShape (same := same) read E z)
    (whole.app common) (W.val.app (atOriginal z))
    (independentWholeAtIndexEquiv_app J.theory φ A B lawA lawB W z)
    (⟨candidate.sort, candidate.source⟩ : Points (K (T := T) n) _)
    (⟨(a z).onSort candidate.sort, candidate.target⟩ : Points (K (T := T) n) _)
  rw [sourceRestored, targetRestored] at comparison
  refine comparison.trans ?_
  let model := (B).model (comparedVertex (same := same) (j := j) z)
  let sort := (a z).onSort candidate.sort
  let asPin (g : K (T := T) n ⟶ model.str.carrier sort) : Points (K (T := T) n) (boundedModeObject model) :=
    ⟨sort, g⟩
  have action := independentPinAction J read φ D E z n W candidate.sort candidate.source
  refine (Iff.of_eq (congrArg (fun value => value = asPin candidate.target) action)).trans ?_
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2, congrArg asPin⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
