import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextTerminals
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoExamples
import Formal.SHIGURE.Part3.SemanticChanges.NamedStructureMapRestriction

/-! # Actual supported contexts of whole finite polynomial diagrams

Original independent finite-diagram models, generating interpretations and
required-Law trees are connected to the existing declaration-context and
polynomial coefficient APIs. The original generators are preserved at their
length-one path indices, and all named relations use their original trees.
-/

open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u wCtx
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext

/-- Transport along an equality of tail contexts fixes the original head
variable. This abstract positional fact keeps selected syntax proofs small. -/
private theorem castVar_here {S : Type u} {Γ Δ : List S} (same : Γ = Δ) (s : S) :
    cast (congrArg (fun ctx => Var ctx s) (congrArg (List.cons s) same))
      (Var.here : Var (s :: Γ) s) = Var.here := by
  cases same
  rfl

/-- The same context transport commutes with an old variable's tail inclusion. -/
private theorem castVar_there {S : Type u} {Γ Δ : List S} (same : Γ = Δ)
    (s : S) {t : S} (i : Var Γ t) :
    cast (congrArg (fun ctx => Var ctx t) (congrArg (List.cons s) same)) (Var.there i) =
      Var.there (cast (congrArg (fun ctx => Var ctx t) same) i) := by
  cases same
  rfl

variable {Q : PrimitivePresentation.{u}} {U : DeclarationContext Q}

/-- Erasing retained witnesses from the selected ordered context gives the
exact original list, with the presentation and context fixed explicitly. -/
private theorem selectedContext_val (Γ : List Q.signature.SortType)
    (kept : Declaration.sorts Γ ⊆ U.declarations) :
    (Selected.context Γ kept).map Subtype.val = Γ :=
  Selected.map_context (U := U) Γ kept

/-- Selecting an original variable and erasing its retained-name witnesses
returns that exact original typed position, including repetitions. -/
private theorem selectVar_mapSorts {Γ : List Q.signature.SortType}
    {s : Q.signature.SortType} (kept : Declaration.sorts Γ ⊆ U.declarations) (i : Var Γ s) :
    cast (congrArg (fun ctx => Var ctx s) (selectedContext_val (U := U) Γ kept))
      ((Selected.selectVar kept i).mapSorts Subtype.val) = i := by
  induction i with
  | here =>
    exact castVar_here (selectedContext_val (U := U) _ _) _
  | @there Γ s t i ih =>
    change cast (congrArg (fun ctx => Var ctx s)
      (congrArg (List.cons t) (selectedContext_val (U := U) Γ _)))
        (Var.there ((Selected.selectVar _ i).mapSorts Subtype.val)) = Var.there i
    rw [castVar_there (selectedContext_val (U := U) Γ ((tailSortsSubset t Γ).trans kept))]
    exact congrArg Var.there (ih _)

/-- Retyping a selected assignment by the original name inclusion recovers
all its original values. No inverse sort function or inhabitation is chosen. -/
private theorem selectedAssignment_mapSorts {X : Q.signature.SortType → Type u}
    {Γ : List Q.signature.SortType} (kept : Declaration.sorts Γ ⊆ U.declarations)
    (xs : Assignment X Γ) :
    cast (congrArg (Assignment X) (selectedContext_val (U := U) Γ kept))
      ((Selected.selectAssignment (fun s _ => Equiv.refl (X s)) kept xs).mapSorts Subtype.val) = xs := by
  apply Assignment.ext
  intro s i
  rw [Assignment.cast_context_apply (selectedContext_val (U := U) Γ kept)]
  have atPosition := congrArg
    (cast (congrArg (fun ctx => Var ctx s) (selectedContext_val (U := U) Γ kept).symm))
    (selectVar_mapSorts kept i)
  have position :
      cast (congrArg (fun ctx => Var ctx s) (selectedContext_val (U := U) Γ kept).symm) i =
        (Selected.selectVar kept i).mapSorts Subtype.val := by
    simpa only [cast_cast, cast_eq] using atPosition.symm
  rw [position, Assignment.mapSorts_apply, Selected.selectAssignment_selectVar]
  rfl

/-- Context equality transport of an input tuple is the ordinary cast
on its assignment type. This generic identity exposes native reduct tuples. -/
private theorem assignmentNdrecCore {S : Type u} (X : S → Type u)
    {Γ Δ : List S} (same : Γ = Δ) (xs : Assignment X Γ) :
    (same ▸ xs : Assignment X Δ) = cast (congrArg (Assignment X) same) xs := by
  cases same
  rfl

/-- Original-name retyping commutes with an equality of selected contexts.
Only the ordered tuple transport is exposed; no model is expanded. -/
private theorem mapSortsCastContextCore {S T : Type u} (f : S → T) (X : T → Type u)
    {Γ Δ : List S} (same : Γ = Δ) (xs : Assignment (X ∘ f) Γ) :
    (cast (congrArg (Assignment (X ∘ f)) same) xs).mapSorts f =
      cast (congrArg (Assignment X) (congrArg (List.map f) same)) (xs.mapSorts f) := by
  cases same
  rfl

/-- The original named reduct has exactly the original restricted graph
semantics. This derives selected Law satisfaction without a finished model
certificate and without altering the original term or inference-tree syntax. -/
private theorem selectedNames_matches [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
    (A : Structure Q.signature) :
    Selected.EvaluationMatches (RestrictedEvaluation.restrict U A)
      ((Selected.names U).restrict A) (fun s _ => Equiv.refl (A.carrier s)) where
  relation r := isEmptyElim r
  domain p := isEmptyElim p
  graph op kept xs x := by
    let inputs := operationInputs op kept
    have args := selectedAssignment_mapSorts (U := U) inputs xs
    rw [SignatureNames.restrict_graph_iff,
      Selected.selectArgs_eq_inputs_cast, Selected.selectResult_eq_output_cast,
      assignmentNdrecCore A.carrier]
    rw [mapSortsCastContextCore (Selected.names U).onSort A.carrier
        (Selected.operation_selectedInputs (keep := kept) rfl).symm,
      cast_cast, cast_cast]
    cases op <;>
      change A.Graph _ (cast (congrArg (Assignment A.carrier)
        (selectedContext_val (U := U) _ inputs))
          ((Selected.selectAssignment (fun s _ => Equiv.refl (A.carrier s)) inputs xs).mapSorts Subtype.val))
        x ↔ A.Graph _ xs x <;>
      rw [args]

/-- Every selected original Law holds in the actual named reduct exactly
when its original written Law holds in the ambient structure. -/
theorem selectedNames_law_iff [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
    (A : Structure Q.signature) (law : Law Q.signature)
    (kept : Declaration.lawBody law ⊆ U.declarations) :
    (Selected.selectLaw law kept).Holds ((Selected.names U).restrict A) ↔ law.Holds A :=
  ((selectedNames_matches A).law_iff law kept).trans
    (RestrictedEvaluation.satisfies_restrict_iff U A law kept)

/-- The original presentation theory has the same empty relation family
as its signature; the explicit owner avoids semireducible instance search. -/
instance primitiveTheoryRelEmpty [IsEmpty Q.signature.Rel] : IsEmpty Q.theory.signature.Rel := by
  change IsEmpty Q.signature.Rel
  infer_instance

/-- Required-Law naming likewise introduces no partial-operation symbols. -/
instance primitiveTheoryPartialEmpty [IsEmpty Q.signature.Partial] : IsEmpty Q.theory.signature.Partial := by
  change IsEmpty Q.signature.Partial
  infer_instance

/-- An arbitrary original ambient natural model restricts directly to the
actual selected theory, including all retained original required Laws. -/
def ambientModelSelect {R : Type u} [CommRing R]
    [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
    {rank : Q.signature.SortType → ℕ} (A : NaturalModel R Q.theory rank)
    (U : DeclarationContext Q) : NaturalModel R (Selected.theory U) (rank ∘ Subtype.val) :=
  ⟨A.val.restrict (Selected.names U), fun K _ _ l => by
    rw [NaturalStructure.toStructure_restrict]
    exact (selectedNames_law_iff (U := U) (A.evaluate K).obj
      (Q.theory.law ⟨l.val.val, l.property⟩) (Declaration.lawBody_subset_of_mem l.val.property)).2
      (A.property K ⟨l.val.val, l.property⟩)⟩

/-- Selection retains the complete original natural-name reduct. -/
theorem ambientModelSelect_val {R : Type u} [CommRing R]
    [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
    {rank : Q.signature.SortType → ℕ} (A : NaturalModel R Q.theory rank)
    (U : DeclarationContext Q) :
    (ambientModelSelect A U).val = A.val.restrict (Selected.names U) := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext

variable {Q : PrimitivePresentation.{u}} [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  {U V : DeclarationContext Q} {R : Type u} [CommRing R]
  {rank : Q.signature.SortType → ℕ}

/-- Selecting the ambient native model and then restricting contexts agrees
with selecting the smaller original declarations directly, on the whole model. -/
theorem ambientModelSelect_contextRestrict (A : NaturalModel R Q.theory rank) (inside : U ≤ V) :
    (ambientModelSelect A V).contextRestrict inside = ambientModelSelect A U := by
  apply Subtype.ext
  change (A.val.restrict (Selected.names V)).restrict (Selected.namesOfLE inside) = _
  rw [NaturalStructure.restrict_comp]
  rfl

/-- Arbitrary coefficient maps commute with selection of all original retained
primitives and Laws, using the original native coefficient action. -/
theorem ambientModelSelect_baseChange {S : Type u} [CommRing S]
    (A : NaturalModel R Q.theory rank) (b : R →+* S) (U : DeclarationContext Q) :
    (ambientModelSelect A U).baseChange b = ambientModelSelect (A.baseChange b) U := by
  apply Subtype.ext
  exact A.val.restrict_baseChange (Selected.names U) b

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k}

/-- Name each original finite diagram Law as required without changing the
independent model's natural operations or its prescribed ranks. -/
def diagramAmbientModel (D : SemanticDiagram P R) (v : P.shape.Vertex) :
    NaturalModel R (diagramPresentation P v).theory (P.rank v) :=
  ⟨(D.models v).val, fun K _ _ l => (D.models v).property K l.val⟩

/-- Any original independent CAN0 diagram supplies its actual selected vertex
models, before choosing a coefficient candidate or an arithmetic syntax image. -/
def diagramContextModel (D : SemanticDiagram P R)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v)) (v : P.shape.Vertex) :=
  ambientModelSelect (diagramAmbientModel D v) (U v)

/-- Every retained natural primitive is literally the original CAN0 vertex's
actual named reduct. This connects the context consumer to every original object. -/
theorem diagramContextModel_val (D : SemanticDiagram P R)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v)) (v : P.shape.Vertex) :
    (diagramContextModel D U v).val = (D.models v).val.restrict (Selected.names (U v)) := rfl

/-- The original CAN0 degree bounds are inherited by the actual context vertex. -/
theorem diagramContextModel_bounded (D : SemanticDiagram P R)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v)) (v : P.shape.Vertex) :
    (diagramContextModel D U v).val.HasDegreeBounds ((P.degree v).restrict (Selected.names (U v))) :=
  (D.bounds v).restrict (Selected.names (U v))

/-- Generate the actual context vertex of every original CAN0 object through
arithmetic trees and the original selected equation root-domain tests. -/
def diagramContextQuotedVertex (D : SemanticDiagram P R)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v)) (v : P.shape.Vertex) :=
  primitiveRecordQuoteModel ((P.degree v).restrict (Selected.names (U v))) (selectedEquation (U v))
    (selectedEquationModel (U v) (diagramContextModel D U v)) (diagramContextModel_bounded D U v)

/-- Whole arithmetic evaluation recovers the same original independently
supplied context model, with every retained original primitive and Law. -/
theorem diagramContextQuotedVertex_model (D : SemanticDiagram P R)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v)) (v : P.shape.Vertex) :
    primitiveRecordEvaluateModel ((P.degree v).restrict (Selected.names (U v))) (selectedEquation (U v))
      (diagramContextQuotedVertex D U v) = selectedEquationModel (U v) (diagramContextModel D U v) :=
  primitiveRecordEvaluateModel_quoteModel _ _ _ _

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.CompletionCandidates

/-- Relabel actual required leaves along a specified Law-name map between
literal theories on the same abstract signature. Every original derivation
node remains a node of the same kind, with the same original sequent. -/
def reindexDerivationCore {sig : Signature.{u}} {L₀ L₁ : Type u}
    (laws₀ : L₀ → Law sig) (laws₁ : L₁ → Law sig) (names : L₀ → L₁)
    (same : ∀ l, laws₀ l = laws₁ (names l)) :
    {Γ : List sig.SortType} → {p q : Formula sig Γ} →
      Derivation (⟨sig, L₀, laws₀⟩ : Theory) p q → Derivation (⟨sig, L₁, laws₁⟩ : Theory) p q
  | _, _, _, .refl p => Derivation.refl (T := (⟨sig, L₁, laws₁⟩ : Theory)) p
  | _, _, _, .cut d e => Derivation.cut (T := (⟨sig, L₁, laws₁⟩ : Theory))
      (reindexDerivationCore laws₀ laws₁ names same d) (reindexDerivationCore laws₀ laws₁ names same e)
  | _, _, _, .required l => by
      change Derivation (⟨sig, L₁, laws₁⟩ : Theory) (laws₀ l).input (laws₀ l).conclusion
      rw [same l]
      exact Derivation.required (T := (⟨sig, L₁, laws₁⟩ : Theory)) (names l)
  | _, _, _, .graph ax => Derivation.graph (T := (⟨sig, L₁, laws₁⟩ : Theory)) ax
  | _, _, _, .rename ρ d => Derivation.rename (T := (⟨sig, L₁, laws₁⟩ : Theory)) ρ
      (reindexDerivationCore laws₀ laws₁ names same d)
  | _, _, _, .truth p => Derivation.truth (T := (⟨sig, L₁, laws₁⟩ : Theory)) p
  | _, _, _, .falsehood p => Derivation.falsehood (T := (⟨sig, L₁, laws₁⟩ : Theory)) p
  | _, _, _, .andLeft p q => Derivation.andLeft (T := (⟨sig, L₁, laws₁⟩ : Theory)) p q
  | _, _, _, .andRight p q => Derivation.andRight (T := (⟨sig, L₁, laws₁⟩ : Theory)) p q
  | _, _, _, .andIntro d e => Derivation.andIntro (T := (⟨sig, L₁, laws₁⟩ : Theory))
      (reindexDerivationCore laws₀ laws₁ names same d) (reindexDerivationCore laws₀ laws₁ names same e)
  | _, _, _, .orLeft p q => Derivation.orLeft (T := (⟨sig, L₁, laws₁⟩ : Theory)) p q
  | _, _, _, .orRight p q => Derivation.orRight (T := (⟨sig, L₁, laws₁⟩ : Theory)) p q
  | _, _, _, .orElim d e => Derivation.orElim (T := (⟨sig, L₁, laws₁⟩ : Theory))
      (reindexDerivationCore laws₀ laws₁ names same d) (reindexDerivationCore laws₀ laws₁ names same e)
  | _, _, _, .existsIntro p x => Derivation.existsIntro (T := (⟨sig, L₁, laws₁⟩ : Theory)) p x
  | _, _, _, .existsElim d => Derivation.existsElim (T := (⟨sig, L₁, laws₁⟩ : Theory))
      (reindexDerivationCore laws₀ laws₁ names same d)
  | _, _, _, .eqRefl x => Derivation.eqRefl (T := (⟨sig, L₁, laws₁⟩ : Theory)) x
  | _, _, _, .eqSubst p x y => Derivation.eqSubst (T := (⟨sig, L₁, laws₁⟩ : Theory)) p x y

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}

/-- The canonical required-name tagging of an original vertex Law leaves
all its written terms and contexts literally unchanged. -/
def diagramLawName (v : P.shape.Vertex) (l : (P.theory v).LawName) :
    (diagramPresentation P v).theory.LawName := ⟨l, rfl⟩

/-- The original derivation is retained node by node while naming each
required leaf by that same actual original finite-diagram Law. -/
def diagramDerivation (v : P.shape.Vertex) {Γ : List (P.signature v).SortType}
    {p q : Formula (P.signature v) Γ} (d : Derivation (P.theory v) p q) :
    Derivation (diagramPresentation P v).theory p q :=
  reindexDerivationCore (P.theory v).law (diagramPresentation P v).theory.law
    (diagramLawName v) (fun _ => rfl) d

/-- Canonically tag the required names in any original interpretation.
Its original replacement program and all original inference-tree nodes remain
unchanged; only the target required-leaf names are reindexed. -/
def diagramInterpretation {a b : P.shape.Vertex}
    (I : Interpretation (P.theory a) (P.theory b)) :
    Interpretation (diagramPresentation P a).theory (diagramPresentation P b).theory where
  onSort := I.onSort
  translation := I.translation
  total f := diagramDerivation b (I.total f)
  quantity q := diagramDerivation b (I.quantity q)
  partialDefined p := diagramDerivation b (I.partialDefined p)
  definedPartial p := diagramDerivation b (I.definedPartial p)
  preserves l := diagramDerivation b (I.preserves l.val)

/-- The actual finite generator is the same canonical required-name map
applied to its original stored interpretation, including every original tree. -/
abbrev diagramRepresentative (e : P.shape.Edge) :=
  diagramInterpretation (P.interpretation e)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k}

/-- The original fixed edge representative has exactly its original sort map;
canonical required-name tagging cannot alter a retained matrix's endpoints. -/
theorem diagramRepresentative_onSort (e : P.shape.Edge) :
    (diagramRepresentative e).onSort = (P.interpretation e).onSort := rfl

/-- The whole original replacement program is unchanged by required-name
tagging, before selecting any context or coefficient candidate. -/
theorem diagramRepresentative_translation (e : P.shape.Edge) :
    (diagramRepresentative e).translation = (P.interpretation e).translation := rfl

/-- Every original independent generator state map is a native preserving
change of the canonically named actual models. The original primitive
equations provide preservation; no chosen polynomial image is required. -/
def diagramAmbientChange (D : SemanticDiagram P R) (e : P.shape.Edge) :
    NaturalLinearPrimitiveChange (diagramRepresentative e)
      (diagramAmbientModel D e.1) (diagramAmbientModel D e.2.1) :=
  ⟨(D.edge e).val, fun K _ _ => {
    total := ((D.edge e).property K).total
    quantity := ((D.edge e).property K).quantity
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p
    partialValue p := isEmptyElim p }⟩

/-- Canonical Law naming retains the entire original all-algebra linear
family, including noninvertible maps and every rectangular matrix entry. -/
theorem diagramAmbientChange_val (D : SemanticDiagram P R) (e : P.shape.Edge) :
    (diagramAmbientChange D e).val = (D.edge e).val := rfl

/-- Shared-sort identity is read directly from the same original generator
family; the canonical representative adds no independent endpoint choice. -/
theorem diagramAmbientChange_shared (D : SemanticDiagram P R) (e : P.shape.Edge) :
    fixesSharedSorts (P.sharedSorts e) (P.sharedRanks e) (diagramAmbientChange D e).val :=
  D.shared e

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)

/-- The original path action respects concatenation at the full derivability
quotient. The proof uses the original interpretation associator and unit;
no strict syntactic composition or new path category is postulated. -/
theorem diagramPathInterpretation_comp {a b c : P.shape.Vertex}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (P.pathInterpretation (p.comp q)).Equivalent
      ((P.pathInterpretation q).comp (P.pathInterpretation p)) := by
  induction q with
  | nil =>
    change (P.pathInterpretation p).Equivalent
      ((Interpretation.identity (P.theory b)).comp (P.pathInterpretation p))
    exact (Interpretation.id_comp (P.pathInterpretation p)).symm
  | @cons c d q e ih =>
    change ((P.interpretation ⟨c, d, e⟩).comp (P.pathInterpretation (p.comp q))).Equivalent
      (((P.interpretation ⟨c, d, e⟩).comp (P.pathInterpretation q)).comp
        (P.pathInterpretation p))
    exact ((P.interpretation ⟨c, d, e⟩).comp_congr_inner ih).trans
      (Interpretation.comp_assoc (P.interpretation ⟨c, d, e⟩)
        (P.pathInterpretation q) (P.pathInterpretation p))

/-- Compose actual stored finite generators, using the original generator
itself at length one. No identity-derived nodes are added to an authored
edge representative's original inference trees. -/
def storedPathInterpretation (P : PolynomialDiagramSpec k) {a : P.shape.Vertex} :
    {b : P.shape.Vertex} → Quiver.Path a b → Interpretation (P.theory a) (P.theory b)
  | _, .nil => Interpretation.identity (P.theory a)
  | _, .cons q e => match q with
    | .nil => P.interpretation ⟨_, _, e⟩
    | .cons r f => (P.interpretation ⟨_, _, e⟩).comp
        (storedPathInterpretation P (.cons r f))

/-- A generating path retains the exact original stored representative,
including its original totality and required-Law derivation nodes. -/
theorem storedPathInterpretation_generator (e : P.shape.Edge) :
    storedPathInterpretation P (Quiver.Hom.toPath e.2.2) = P.interpretation e := rfl

/-- The existing raw path action and the same stored-edge composition have
the same original quotient arrow. Only the redundant initial identity is
removed, using the existing original interpretation unit proof. -/
theorem pathInterpretation_stored {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    (P.pathInterpretation p).Equivalent (storedPathInterpretation P p) := by
  induction p with
  | nil => exact Interpretation.Equivalent.refl _
  | @cons b c p e ih =>
    cases p with
    | nil => exact Interpretation.comp_id (P.interpretation ⟨_, _, e⟩)
    | cons r f => exact (P.interpretation ⟨_, _, e⟩).comp_congr_inner ih

/-- The exact stored-edge path representatives compose in the original
quotient, by the old raw-path equation and the proved unit normalization. -/
theorem storedPathInterpretation_comp {a b c : P.shape.Vertex}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (storedPathInterpretation P (p.comp q)).Equivalent
      ((storedPathInterpretation P q).comp (storedPathInterpretation P p)) :=
  (pathInterpretation_stored P (p.comp q)).symm.trans
    ((diagramPathInterpretation_comp P p q).trans
      (Interpretation.comp_congr (pathInterpretation_stored P p) (pathInterpretation_stored P q)))

/-- The original named relation gives the quotient equality between stored
roots. Authored inference trees are separate primitive DiagramPathTrees data;
this quotient equality forgets which derivations supplied that relation. -/
theorem storedPathInterpretation_relation (r : P.shape.RelationName) :
    (storedPathInterpretation P (P.shape.left r)).Equivalent
      (storedPathInterpretation P (P.shape.right r)) :=
  (pathInterpretation_stored P (P.shape.left r)).symm.trans
    ((P.relationTyping r).trans (pathInterpretation_stored P (P.shape.right r)))

/-- Original authored coherence trees for the exact stored path
representatives. These are primitive syntactic data, supplied before any
context. Their actual declaration supports are tested separately by Closed. -/
structure DiagramPathTrees where
  /-- Both originally supplied unit trees at each path object. -/
  unit (v : Paths P.shape.Vertex) :
    ComparisonWitness (diagramInterpretation (storedPathInterpretation P (𝟙 v)))
      (Interpretation.identity (diagramPresentation P v).theory)
  /-- Both originally supplied trees at each actual pair of composable paths. -/
  composition {a b c : Paths P.shape.Vertex} (p : a ⟶ b) (q : b ⟶ c) :
    ComparisonWitness (diagramInterpretation (storedPathInterpretation P (p ≫ q)))
      ((diagramInterpretation (storedPathInterpretation P q)).comp
        (diagramInterpretation (storedPathInterpretation P p)))
  /-- Both authored named-relation trees between the original stored roots. -/
  identification (r : P.shape.RelationName) :
    ComparisonWitness (diagramInterpretation (storedPathInterpretation P (P.shape.left r)))
      (diagramInterpretation (storedPathInterpretation P (P.shape.right r)))

/-- A convenience choice of coherence witnesses from the original quotient
equalities. This default is not an authored-tree provenance claim. Its actual
chosen trees must still pass the same separate Closed test when used. -/
def defaultDiagramPathTrees : DiagramPathTrees P where
  unit _ := {
    sorts := rfl
    operation _ := ⟨Derivation.refl _, Derivation.refl _⟩
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p }
  composition p q := {
    sorts := (storedPathInterpretation_comp P p q).onSort_eq
    operation op := ⟨
      diagramDerivation _ (Classical.choice
        (((storedPathInterpretation_comp P p q).translation_equivalent.1 op).1)),
      diagramDerivation _ (Classical.choice
        (((storedPathInterpretation_comp P p q).translation_equivalent.1 op).2))⟩
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p }
  identification r := {
    sorts := (storedPathInterpretation_relation P r).onSort_eq
    operation op := ⟨
      diagramDerivation _ (Classical.choice (((storedPathInterpretation_relation P r).translation_equivalent.1 op).1)),
      diagramDerivation _ (Classical.choice (((storedPathInterpretation_relation P r).translation_equivalent.1 op).2))⟩
    relation a := isEmptyElim a
    partialDomain p := isEmptyElim p }

/-- Install the original authored trees verbatim at every original path
index. Representatives remain the exact stored generators; restriction consumes
these same supplied unit, composition and named-identification trees. -/
def diagramPathChoices (trees : DiagramPathTrees P) : ChosenInterpretations (Paths P.shape.Vertex) where
  presentation v := diagramPresentation P v
  rep p := diagramInterpretation (storedPathInterpretation P p)
  unit := trees.unit
  composition := trees.composition
  identificationIndex := P.shape.RelationName
  identificationSource := P.shape.source
  identificationTarget := P.shape.target
  identificationLeft r := diagramInterpretation (storedPathInterpretation P (P.shape.left r))
  identificationRight r := diagramInterpretation (storedPathInterpretation P (P.shape.right r))
  identification := trees.identification


/-- Restrict the original path representatives and original relation trees
using their existing closed-context support, on all path indices at once. -/
def diagramRestrictedPathChoices
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v))) : ChosenInterpretations (Paths P.shape.Vertex) :=
  (diagramPathChoices P trees).restrict (fun v => U (show P.shape.Vertex from v)) closed

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

/-- Retain an original finite generator at its original length-one path
index, using that representative's actual original proof-tree supports. -/
def diagramSelectedEdge (e : P.shape.Edge) :
    Interpretation (Selected.theory (U e.1)) (Selected.theory (U e.2.1)) :=
  (closed.representative (Quiver.Hom.toPath e.2.2)).restrictedInterpretation

/-- Compose the actual retained finite generators in the existing path
syntax. Only the installed original generator indices occur in this action. -/
def diagramSelectedPath {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    Interpretation (Selected.theory (U a)) (Selected.theory (U b)) :=
  diagramPathInterpretation P.shape (fun v => Selected.theory (U v))
    (diagramSelectedEdge P U trees closed) p

/-- The actual retained finite-generator path has exactly the quotient arrow
of the original supported path representative. The existing functor laws
provide all associators and units, rather than a new coherence certificate. -/
theorem diagramSelectedPath_arrow {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    Theory.ofInterpretation (diagramSelectedPath P U trees closed p) =
      ((diagramPathChoices P trees).restrictedTheoryFunctor (fun v => U (show P.shape.Vertex from v)) closed).map p := by
  let F := (diagramPathChoices P trees).restrictedTheoryFunctor (fun v => U (show P.shape.Vertex from v)) closed
  induction p with
  | nil =>
    change Theory.ofInterpretation (Interpretation.identity _) = F.map (𝟙 (show Paths P.shape.Vertex from a))
    rw [Theory.ofInterpretation_id, F.map_id]
  | @cons b c p e ih =>
    change Theory.ofInterpretation ((diagramSelectedEdge P U trees closed ⟨b, c, e⟩).comp
      (diagramSelectedPath P U trees closed p)) = F.map (p.comp (Quiver.Hom.toPath e))
    rw [← Theory.ofInterpretation_comp, ih]
    change F.map p ≫ F.map (Quiver.Hom.toPath e) = F.map (p.comp (Quiver.Hom.toPath e))
    exact (F.map_comp p (Quiver.Hom.toPath e)).symm

/-- Every original named relation descends to the actual retained finite
generators. Both original relation trees are selected by the existing closed
context construction, so no completed target relation is an input premise. -/
theorem diagramSelectedPath_relation (r : P.shape.RelationName) :
    (diagramSelectedPath P U trees closed (P.shape.left r)).Equivalent
      (diagramSelectedPath P U trees closed (P.shape.right r)) := by
  apply (Theory.ofInterpretation_eq_iff _ _).1
  rw [diagramSelectedPath_arrow, diagramSelectedPath_arrow]
  exact Quotient.sound ((diagramRestrictedPathChoices P U trees closed).identification r).equivalent

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {a b c : P.shape.Vertex}
  (U : DeclarationContext (diagramPresentation P a))
  (V : DeclarationContext (diagramPresentation P b))
  (W : DeclarationContext (diagramPresentation P c))

/-- Retyping required Laws preserves the actual derivability quotient of
interpretations. Both originally supplied directions are transported node by
node, rather than assuming a target interpretation comparison. -/
theorem selectedEquationInterpretation_equivalent
    {I J : Interpretation (Selected.theory U) (Selected.theory V)} (same : I.Equivalent J) :
    (selectedEquationInterpretation U V I).Equivalent (selectedEquationInterpretation U V J) :=
  ⟨same.onSort_eq,
    (fun op => ⟨(same.translation_equivalent.1 op).1.map (selectedEquationDerivation V),
      (same.translation_equivalent.1 op).2.map (selectedEquationDerivation V)⟩),
    (fun r => isEmptyElim r), (fun p => isEmptyElim p)⟩

/-- Required-Law retyping changes no primitive replacement in the actual
composite. The composition comparison is constructed from reflexive
derivations of those same original translated graphs. -/
theorem selectedEquationInterpretation_comp
    (I : Interpretation (Selected.theory U) (Selected.theory V))
    (J : Interpretation (Selected.theory V) (Selected.theory W)) :
    (selectedEquationInterpretation U W (J.comp I)).Equivalent
      ((selectedEquationInterpretation V W J).comp (selectedEquationInterpretation U V I)) :=
  Interpretation.Equivalent.of_translation rfl (Translation.Equivalent.refl _)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

/-- The actual target finite generator has the original retained replacement
program, now with exactly its selected literal polynomial equation theory. -/
def diagramSelectedEquationEdge (e : P.shape.Edge) :=
  selectedEquationInterpretation (U e.1) (U e.2.1) (diagramSelectedEdge P U trees closed e)

/-- Original finite paths are evaluated using the actual target equation
theories and the same retained generating edges. -/
def diagramSelectedEquationPath {a b : P.shape.Vertex} (p : Quiver.Path a b) :=
  diagramPathInterpretation P.shape (fun v => equationTheory (selectedEquation (U v)))
    (diagramSelectedEquationEdge P U trees closed) p

/-- The target equation-theory path is the original retained path with only
its required-Law typing changed. This supplies composition at arbitrary path
length without requiring a new completed target relation premise. -/
theorem diagramSelectedEquationPath_equivalent {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    (diagramSelectedEquationPath P U trees closed p).Equivalent
      (selectedEquationInterpretation (U a) (U b) (diagramSelectedPath P U trees closed p)) := by
  induction p with
  | nil =>
    exact Interpretation.Equivalent.of_translation rfl (Translation.Equivalent.refl _)
  | @cons b c p e ih =>
    exact ((diagramSelectedEquationEdge P U trees closed ⟨b, c, e⟩).comp_congr_inner ih).trans
      (selectedEquationInterpretation_comp (U a) (U b) (U c)
        (diagramSelectedPath P U trees closed p) (diagramSelectedEdge P U trees closed ⟨b, c, e⟩)).symm

/-- Every named original path equation holds for the actual selected
polynomial equation theories. The original relation witnesses and actual
selected inference trees prove it; no target relation is supplied as data. -/
theorem diagramSelectedEquationPath_relation (r : P.shape.RelationName) :
    (diagramSelectedEquationPath P U trees closed (P.shape.left r)).Equivalent
      (diagramSelectedEquationPath P U trees closed (P.shape.right r)) :=
  (diagramSelectedEquationPath_equivalent P U trees closed (P.shape.left r)).trans
    ((selectedEquationInterpretation_equivalent (U (P.shape.source r)) (U (P.shape.target r))
      (diagramSelectedPath_relation P U trees closed r)).trans
        (diagramSelectedEquationPath_equivalent P U trees closed (P.shape.right r)).symm)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open DeclarationContext PolynomialRealizations

variable {Q : PrimitivePresentation.{u}}
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  (U : DeclarationContext Q) {sig : Signature.{u}}

/-- Factor the actual original fixed names through retained declarations.
Only original sort and symbol membership is supplied; no fixed model or
finished reduct equation is part of these syntactic inputs. -/
def retainedFixedNames (names : SignatureNames sig Q.signature)
    (sorts : ∀ s, Declaration.sort (names.onSort s) ∈ U.declarations)
    (totals : ∀ f, Declaration.total (names.onTotal f) ∈ U.declarations)
    (quantities : ∀ q, Declaration.quantity (names.onQuantity q) ∈ U.declarations) :
    SignatureNames sig (Selected.signature U) where
  onSort s := ⟨names.onSort s, sorts s⟩
  onTotal f := ⟨names.onTotal f, totals f⟩
  onRel r := ⟨names.onRel r, isEmptyElim (names.onRel r)⟩
  onPartial p := ⟨names.onPartial p, isEmptyElim (names.onPartial p)⟩
  onQuantity q := ⟨names.onQuantity q, quantities q⟩
  totalArity f := by
    apply Selected.ambientArity_injective
    simpa only [Selected.ambientArity, List.map_map, Function.comp_def] using
      (names.totalArity f).trans
        ((Selected.names U).totalArity ⟨names.onTotal f, totals f⟩).symm
  relInputs r := isEmptyElim (names.onRel r)
  partialArity p := isEmptyElim (names.onPartial p)
  quantityArity q := by
    apply Selected.ambientArity_injective
    simpa only [Selected.ambientArity, List.map_map, Function.comp_def] using
      (names.quantityArity q).trans
        ((Selected.names U).quantityArity ⟨names.onQuantity q, quantities q⟩).symm

/-- The selected fixed inclusion is still injective on every original sort
and primitive family, with exactly the original names underneath. -/
def retainedFixedSubsignature (names : Subsignature sig Q.signature)
    (sorts : ∀ s, Declaration.sort (names.val.onSort s) ∈ U.declarations)
    (totals : ∀ f, Declaration.total (names.val.onTotal f) ∈ U.declarations)
    (quantities : ∀ q, Declaration.quantity (names.val.onQuantity q) ∈ U.declarations) :
    Subsignature sig (Selected.signature U) :=
  ⟨retainedFixedNames U names.val sorts totals quantities,
    (fun _ _ same => names.property.1 (congrArg Subtype.val same)),
    (fun _ _ same => names.property.2.1 (congrArg Subtype.val same)),
    (fun _ _ same => names.property.2.2.1 (congrArg Subtype.val same)),
    (fun _ _ same => names.property.2.2.2.1 (congrArg Subtype.val same)),
    (fun _ _ same => names.property.2.2.2.2 (congrArg Subtype.val same))⟩

/-- Forgetting only retained witnesses gives precisely the original fixed
name map, including all original arity equalities by proof irrelevance. -/
theorem retainedFixedNames_comp (names : SignatureNames sig Q.signature)
    (sorts : ∀ s, Declaration.sort (names.onSort s) ∈ U.declarations)
    (totals : ∀ f, Declaration.total (names.onTotal f) ∈ U.declarations)
    (quantities : ∀ q, Declaration.quantity (names.onQuantity q) ∈ U.declarations) :
    (Selected.names U).comp (retainedFixedNames U names sorts totals quantities) = names := rfl

/-- The original fixed natural reduct survives on the entire original fixed
signature after selecting the actual retained declarations. -/
theorem retainedFixedNames_restrict {R : Type u} [CommRing R]
    {rank : Q.signature.SortType → ℕ} (A : NaturalStructure R Q.signature rank)
    (names : SignatureNames sig Q.signature)
    [IsEmpty sig.Rel] [IsEmpty sig.Partial]
    (sorts : ∀ s, Declaration.sort (names.onSort s) ∈ U.declarations)
    (totals : ∀ f, Declaration.total (names.onTotal f) ∈ U.declarations)
    (quantities : ∀ q, Declaration.quantity (names.onQuantity q) ∈ U.declarations) :
    (A.restrict (Selected.names U)).restrict (retainedFixedNames U names sorts totals quantities) =
      A.restrict names := by
  rw [NaturalStructure.restrict_comp]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open DeclarationContext

variable {Q : PrimitivePresentation.{u}} {U : DeclarationContext Q}

/-- At its actual graph root, selection changes only the ordered context
of the original replacement term. This uses the public graph-at selection
API and keeps every original binder and variable position. -/
private theorem ambientSelectedTermGraph {Γ : List Q.signature.SortType}
    {s : Q.signature.SortType} (t : Term Q.signature Γ s)
    (hΓ : Declaration.sorts Γ ⊆ U.declarations)
    (hs : Declaration.sort s ∈ U.declarations)
    (ht : Selected.termReferences t ⊆ U.declarations)
    (hg : Declaration.formulaSupport t.graph ⊆ U.declarations) :
    cast (congrArg (Formula (Selected.signature U))
      (Selected.context_cons s Γ (Declaration.sorts_cons_subset hs hΓ)))
      (Selected.selectFormula t.graph hg) = (Selected.selectTerm t hΓ hs ht).graph := by
  simp only [Term.graph_eq_graphAt] at hg ⊢
  let hΔ := Declaration.sorts_cons_subset hs hΓ
  let alignment := Selected.context_cons s Γ hΔ
  let name : Selected.SortName U := ⟨s, hs⟩
  have graph := Selected.selectFormula_graphAt t (fun i => .there i) .here hΓ hΔ ht hg
  have moved := congrArg (cast (congrArg (Formula (Selected.signature U)) alignment)) graph
  rw [Term.graphAt_cast_context rfl alignment] at moved
  have shifted := Selected.selectRenaming_there_cast hs hΓ hΓ (fun i => i)
  simp only [Selected.selectRenaming_id] at shifted
  exact moved.trans (congrArg₂ (fun (mapVars : Renaming (Selected.context Γ hΓ)
      (name :: Selected.context Γ hΓ))
    (out : Var (name :: Selected.context Γ hΓ) name) =>
      (Selected.selectTerm t hΓ hs ht).graphAt mapVars out)
    shifted (Selected.selectVar_cast_here hΔ))

/-- Every selected replacement term evaluates exactly as its original
ambient term, on the same original argument tuple and actual named reduct.
This reads the native graph semantics before constructing any model map. -/
theorem ambientSelectedTerm_evaluates_iff
    [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
    (A : Structure Q.signature) {Γ : List Q.signature.SortType}
    {s : Q.signature.SortType} (t : Term Q.signature Γ s)
    (hΓ : Declaration.sorts Γ ⊆ U.declarations)
    (hs : Declaration.sort s ∈ U.declarations)
    (ht : Selected.termReferences t ⊆ U.declarations)
    (hg : Declaration.formulaSupport t.graph ⊆ U.declarations)
    (xs : Assignment A.carrier Γ) (y : A.carrier s) :
    (Selected.selectTerm t hΓ hs ht).Evaluates ((Selected.names U).restrict A)
      (Selected.selectAssignment (fun s _ => Equiv.refl (A.carrier s)) hΓ xs) y ↔
        t.Evaluates A xs y := by
  let e : Selected.CarrierEquiv U A.carrier ((Selected.names U).restrict A).carrier :=
    fun s _ => Equiv.refl (A.carrier s)
  have same := ((selectedNames_matches (U := U) A).formula_iff t.graph hg
    (Assignment.cons y xs)).trans
      (RestrictedEvaluation.restrict_holds_iff U A t.graph hg (Assignment.cons y xs))
  have transport := Formula.holds_cast_context
    (Selected.context_cons s Γ (Declaration.sorts_cons_subset hs hΓ))
    (Selected.selectFormula t.graph hg) ((Selected.names U).restrict A)
    (Selected.selectAssignment e (Declaration.sorts_cons_subset hs hΓ) (Assignment.cons y xs))
  rw [ambientSelectedTermGraph t hΓ hs ht hg,
    Selected.selectAssignment_cons_cast e hs hΓ y xs] at transport
  have graph := transport.trans same
  simpa only [Term.graph_eq_graphAt, Term.holds_graphAt,
    Assignment.pull_cons_there, Assignment.pull_id, Assignment.cons_here,
    Equiv.refl_apply] using graph

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

universe v w z

/-- A native square between two arrows over the same original theory arrow
is a total square after including both actual fiber comparisons. The proof
uses the existing unit and compositor coherence, rather than replacing κ. -/
private theorem totalSquare_of_nativeSquare {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) {X Y : J}
    {A₀ B₀ : F.obj ⟨Opposite.op X⟩} {A₁ B₁ : F.obj ⟨Opposite.op Y⟩}
    (u : X ⟶ Y)
    (h : A₀ ⟶ (F.map u.op.toLoc).toFunctor.obj A₁)
    (h' : B₀ ⟶ (F.map u.op.toLoc).toFunctor.obj B₁)
    (a : A₀ ⟶ B₀) (b : A₁ ⟶ B₁)
    (square : a ≫ h' =
      h ≫ (F.map u.op.toLoc).toFunctor.map b) :
    (Pseudofunctor.CoGrothendieck.ι F X).map a ≫
      (⟨u, h'⟩ : (⟨X, B₀⟩ : TotalCategory F) ⟶ ⟨Y, B₁⟩) =
        (⟨u, h⟩ : (⟨X, A₀⟩ : TotalCategory F) ⟶ ⟨Y, A₁⟩) ≫
          (Pseudofunctor.CoGrothendieck.ι F Y).map b := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp)
  simp [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.ι,
    F.mapComp_id_right_inv_app, F.mapComp_id_left_inv_app,
    CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso,
    CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso,
    PrelaxFunctor.map₂_eqToHom, ← CategoryTheory.Cat.Hom₂.comp_app,
    ← Functor.map_comp_assoc, ← NatTrans.naturality_assoc]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun f => f ≫ _) square

/-- A fully abstract native square supplies E22's complete comparison,
with the existing theory units on the two actual fiber isomorphisms.
The generic CoGrothendieck composition is proved before any concrete finite
diagram is substituted, so its original κ is retained without expansion. -/
private def nativeFiberComparison {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) {X Y : J}
    {A₀ B₀ : F.obj ⟨Opposite.op X⟩} {A₁ B₁ : F.obj ⟨Opposite.op Y⟩}
    (u : X ⟶ Y)
    (h : A₀ ⟶ (F.map u.op.toLoc).toFunctor.obj A₁)
    (h' : B₀ ⟶ (F.map u.op.toLoc).toFunctor.obj B₁)
    (a : A₀ ≅ B₀) (b : A₁ ≅ B₁)
    (square : a.hom ≫ h' = h ≫ (F.map u.op.toLoc).toFunctor.map b.hom) :
    TotalComparison F
      (show (⟨X, A₀⟩ : TotalCategory F) ⟶ ⟨Y, A₁⟩ from ⟨u, h⟩)
      (show (⟨X, B₀⟩ : TotalCategory F) ⟶ ⟨Y, B₁⟩ from ⟨u, h'⟩) := by
  let d : TotalComparisonData F ⟨X, A₀⟩ ⟨Y, A₁⟩ ⟨X, B₀⟩ ⟨Y, B₁⟩ := {
    source := ⟨Iso.refl X, a ≪≫ (Cat.Hom.toNatIso (F.mapId ⟨Opposite.op X⟩)).symm.app B₀⟩
    target := ⟨Iso.refl Y, b ≪≫ (Cat.Hom.toNatIso (F.mapId ⟨Opposite.op Y⟩)).symm.app B₁⟩ }
  refine ⟨d, (d.square_iff _ _).2 ?_⟩
  change (Pseudofunctor.CoGrothendieck.ι F X).map a.hom ≫
      (⟨u, h'⟩ : (⟨X, B₀⟩ : TotalCategory F) ⟶ ⟨Y, B₁⟩) =
    (⟨u, h⟩ : (⟨X, A₀⟩ : TotalCategory F) ⟶ ⟨Y, A₁⟩) ≫
      (Pseudofunctor.CoGrothendieck.ι F Y).map b.hom
  exact totalSquare_of_nativeSquare F u h h' a.hom b.hom square

end SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k} {D E : SemanticDiagram P R}

/-- The original simultaneous vertex family and its all-algebra generator
square supply E22's full actual comparison. Each incident edge consumes the
same original vertex isomorphism. The abstract native composition theorem
retains the existing theory units and κ before substituting this whole input. -/
def diagramTotalComparison (a : WholeDiagramComparison D E) (e : P.shape.Edge) :
    TotalComparison (polynomialTotalSemantics.{u} R) (diagramTotalChange D e) (diagramTotalChange E e) :=
  nativeFiberComparison (polynomialTotalSemantics.{u} R)
    (X := diagramPolynomialTheory P e.1) (Y := diagramPolynomialTheory P e.2.1)
    (A₀ := (diagramTotalModel D e.1).fiber) (B₀ := (diagramTotalModel E e.1).fiber)
    (A₁ := (diagramTotalModel D e.2.1).fiber) (B₁ := (diagramTotalModel E e.2.1).fiber)
    (show diagramPolynomialTheory P e.1 ⟶ diagramPolynomialTheory P e.2.1 from
      ObjectProperty.homMk (Theory.ofInterpretation (P.interpretation e)))
    (diagramTotalChange D e).fiber (diagramTotalChange E e).fiber
    (naturalModelCategoryIso.{u} (T := (diagramPolynomialTheory P e.1).obj) (a.vertexIso e.1))
    (naturalModelCategoryIso.{u} (T := (diagramPolynomialTheory P e.2.1).obj) (a.vertexIso e.2.1))
    (by
      apply NaturalModels.hom_ext (T := (diagramPolynomialTheory P e.1).obj)
      intro K inst alg s x
      change (E.edge e).val.app K s ((a.vertexIso e.1).hom.app K s x) =
        (a.vertexIso e.2.1).hom.app K ((P.interpretation e).onSort s)
          ((D.edge e).val.app K s x)
      exact a.square e K s x)

/-- The original whole-diagram comparison is consumed by E22's existing
full arrow-isomorphism equivalence, including its independent inverse states. -/
def diagramTotalArrowComparison (a : WholeDiagramComparison D E) (e : P.shape.Edge) :
    Arrow.mk (diagramTotalChange D e) ≅ Arrow.mk (diagramTotalChange E e) :=
  totalComparisonArrowIsoEquiv (polynomialTotalSemantics R) _ _ (diagramTotalComparison a e)

end SHIGURE.ConstrainedChanges.PolynomialTotalTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.SetTheory

variable {P Q : PrimitivePresentation.{u}} {U : DeclarationContext P} {V : DeclarationContext Q}
  {I : Interpretation P.theory Q.theory}

/-- Selection and the original interpreted state map commute on the entire
ordered input tuple, including repetitions and noninjective sort maps.
The proof consumes the original representative's positional selection API. -/
private theorem selectedMappedAssignment
    (support : RepresentativeSupported I U V)
    {X : P.signature.SortType → Type u} {Y : Q.signature.SortType → Type u}
    (m : ∀ s, X s → Y (I.onSort s))
    {Γ : List P.signature.SortType} (kept : Declaration.sorts Γ ⊆ U.declarations)
    (xs : Assignment X Γ) :
    cast (congrArg (Assignment (fun s : Selected.SortName V => Y s.val)) (support.context_map Γ kept))
      (((Selected.selectAssignment (fun s _ => Equiv.refl (X s)) kept xs).map
        (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort) =
      Selected.selectAssignment (X := Y) (Y := fun s : Selected.SortName V => Y s.val)
        (fun s _ => Equiv.refl (Y s)) (support.mapSortsSupported kept)
        ((xs.map m).mapSorts I.onSort) := by
  apply Assignment.ext
  intro t index
  obtain ⟨j, rfl⟩ : ∃ j : Var (Γ.map I.onSort) t.val,
      Selected.selectVar (support.mapSortsSupported kept) j = index :=
    ⟨Selected.ambientVar (support.mapSortsSupported kept) index,
      Selected.selectVar_ambientVar _ index⟩
  refine Var.forall_mapSorts I.onSort (P := fun {s} j =>
    (cast (congrArg (Assignment (fun s : Selected.SortName V => Y s.val)) (support.context_map Γ kept))
      (((Selected.selectAssignment (fun s _ => Equiv.refl (X s)) kept xs).map
        (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort))
      (Selected.selectVar (support.mapSortsSupported kept) j) =
    (Selected.selectAssignment (X := Y) (Y := fun s : Selected.SortName V => Y s.val)
        (fun s _ => Equiv.refl (Y s)) (support.mapSortsSupported kept)
      ((xs.map m).mapSorts I.onSort)) (Selected.selectVar (support.mapSortsSupported kept) j)) ?_ j
  intro s i
  rw [Assignment.cast_context_apply (support.context_map Γ kept)]
  have position := support.mapSorts_selectVar kept i
  have inverse := congrArg (cast (congrArg
    (fun ctx => Var ctx (support.onSort ⟨s, varKept kept i⟩)) (support.context_map Γ kept).symm)) position
  have inversePosition :
      cast (congrArg (fun ctx => Var ctx (support.onSort ⟨s, varKept kept i⟩))
        (support.context_map Γ kept).symm)
          (Selected.selectVar (support.mapSortsSupported kept) (i.mapSorts I.onSort)) =
      (Selected.selectVar kept i).mapSorts support.onSort := by
    simpa only [cast_cast, cast_eq] using inverse.symm
  rw [inversePosition, Assignment.mapSorts_apply, Assignment.map_apply,
    Selected.selectAssignment_selectVar, Selected.selectAssignment_selectVar,
    Assignment.mapSorts_apply, Assignment.map_apply]
  rfl

/-- Retyping both a term and its input tuple along the same context equality
preserves its original evaluation judgment. -/
private theorem termCastEvaluates {sig : Signature.{u}} {Γ Δ : List sig.SortType}
    {s : sig.SortType} (same : Γ = Δ) (t : Term sig Γ s) (A : Structure sig)
    (xs : Assignment A.carrier Γ) (y : A.carrier s) :
    (t.castContext same).Evaluates A (cast (congrArg (Assignment A.carrier) same) xs) y ↔
      t.Evaluates A xs y := by
  cases same
  rfl

variable [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  {R : Type u} [CommRing R]
  {m : P.signature.SortType → ℕ} {n : Q.signature.SortType → ℕ}

/-- Retain each independently supplied original linear map at the same
retained source sort. Original sort transport determines its target carrier. -/
def ambientSelectedLinearFamily (support : RepresentativeSupported I U V)
    (H : NaturalLinearStateFamily R I.onSort m n) :
    NaturalLinearStateFamily R support.restrictedInterpretation.onSort
      (m ∘ Subtype.val) (n ∘ Subtype.val) := fun s => H s.val

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial] in
/-- Every actual native state-map value is the same original component;
this does not require invertibility, positive ranks or a nonzero ring. -/
theorem ambientSelectedLinearFamily_apply (support : RepresentativeSupported I U V)
    (H : NaturalLinearStateFamily R I.onSort m n)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName U)
    (x : Fin (m s.val) → K) :
    (ambientSelectedLinearFamily support H).app K s x = H.app K s.val x := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.SetTheory

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]

/-- The actual retained total operation takes the same original value at
its original selected input tuple. This is read from native graph semantics. -/
private theorem ambientSelected_total (A : Structure P.signature)
    (f : P.signature.Total) (kept : Declaration.total f ∈ U.declarations)
    (xs : Assignment A.carrier (P.signature.totalArity f).inputs) :
    ((Selected.names U).restrict A).total ⟨f, kept⟩
      (Selected.selectArgs (fun s _ => Equiv.refl (A.carrier s)) (.total f)
        (Declaration.ofOperation_total_mem f kept) xs) = A.total f xs := by
  have graph := ((selectedNames_matches (U := U) A).graph (.total f)
    (Declaration.ofOperation_total_mem f kept) xs (A.total f xs)).2
      ((A.graph_total_iff f xs _).2 rfl)
  simpa only [Selected.operation_total, Structure.graph_total_iff,
    Selected.selectResult_total, Equiv.refl_apply] using graph

/-- The original quantity value is retained with its own original input
arity and selected output, including nonlinear quantities. -/
private theorem ambientSelected_quantity (A : Structure P.signature)
    (q : P.signature.Quantity) (kept : Declaration.quantity q ∈ U.declarations)
    (xs : Assignment A.carrier (P.signature.quantityArity q).inputs) :
    ((Selected.names U).restrict A).quantity ⟨q, kept⟩
      (Selected.selectArgs (fun s _ => Equiv.refl (A.carrier s)) (.quantity q)
        (Declaration.ofOperation_quantity_mem q kept) xs) = A.quantity q xs := by
  have graph := ((selectedNames_matches (U := U) A).graph (.quantity q)
    (Declaration.ofOperation_quantity_mem q kept) xs (A.quantity q xs)).2
      ((A.graph_quantity_iff q xs _).2 rfl)
  have result : Selected.selectResult (U := U) (X := A.carrier)
      (Y := fun s : Selected.SortName U => A.carrier s.val) (fun s _ => Equiv.refl (A.carrier s))
      (.quantity q) (Declaration.ofOperation_quantity_mem q kept) (A.quantity q xs) =
        A.quantity q xs := rfl
  simpa only [Selected.operation_quantity, Structure.graph_quantity_iff, result] using graph

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.SetTheory

variable {P Q : PrimitivePresentation.{u}} {U : DeclarationContext P} {V : DeclarationContext Q}
  {I : Interpretation P.theory Q.theory}
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]

/-- Every originally preserving primitive evaluation selects to the actual
retained replacement program. The original tuple map is transported by the
same original variable-position square used by representative selection. -/
private theorem ambientSelected_operation_evaluates
    (support : RepresentativeSupported I U V)
    {X : P.signature.SortType → Type u} (B : Structure Q.signature)
    (m : ∀ s, X s → B.carrier (I.onSort s))
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations)
    (xs : Assignment X op.arity.inputs) (y : X op.arity.output)
    (original : (I.translation.operation op).Evaluates B ((xs.map m).mapSorts I.onSort) (m _ y)) :
    (support.operation op kept).Evaluates ((Selected.names V).restrict B)
      (((Selected.selectAssignment (fun s _ => Equiv.refl (X s)) (operationInputs op kept) xs).map
        (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort) (m _ y) := by
  have selected := (ambientSelectedTerm_evaluates_iff (U := V) B (I.translation.operation op)
    (support.mapSortsSupported (operationInputs op kept))
    (support.sorts op.arity.output (operationOutput op kept))
    (support.operationReferences op kept) (support.operations op kept)
    ((xs.map m).mapSorts I.onSort) (m _ y)).2 original
  rw [← support.operation_recover op kept,
    ← selectedMappedAssignment support m (operationInputs op kept) xs] at selected
  exact (termCastEvaluates (support.context_map op.arity.inputs (operationInputs op kept))
    (support.operation op kept) ((Selected.names V).restrict B) _ (m _ y)).1 selected

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.SetTheory

variable {P Q : PrimitivePresentation.{u}} {U : DeclarationContext P} {V : DeclarationContext Q}
  {I : Interpretation P.theory Q.theory}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]

/-- Construction 7.5. The actual named native model retains all selected original required
Laws by the proved native graph comparison. This is an object of the existing
Model category, with no additional preservation or image certificate. -/
def ambientNativeModel {P : PrimitivePresentation.{u}}
    [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
    (A : Model P.theory) (U : DeclarationContext P) : Model (Selected.theory U) :=
  ⟨(Selected.names U).restrict A.obj, fun l =>
    (selectedNames_law_iff (U := U) A.obj
      (P.theory.law ⟨l.val.val, l.property⟩)
        (Declaration.lawBody_subset_of_mem l.val.property)).2
          (A.property ⟨l.val.val, l.property⟩)⟩

/-- Construction 7.5. Original primitive preservation restricts to the actual selected native
models, on all raw carrier maps. No new target-preservation premise is used. -/
theorem ambientNativePreserves
    (support : RepresentativeSupported I U V) (A : Model P.theory) (B : Model Q.theory)
    (m : CarrierMaps I A B) (original : PrimitivePreserves I A B m) :
    PrimitivePreserves support.restrictedInterpretation (ambientNativeModel A U) (ambientNativeModel B V)
      (fun s : Selected.SortName U => m s.val) where
  total f xs := by
    let kept := Declaration.ofOperation_total_mem f.val f.property
    obtain ⟨xs, rfl⟩ := (Selected.assignmentEquiv
      (fun s _ => Equiv.refl (A.obj.carrier s)) (operationInputs (.total f.val) kept)).surjective xs
    change (support.operation (.total f.val) kept).Evaluates ((Selected.names V).restrict B.obj)
      (((Selected.selectAssignment (fun s _ => Equiv.refl (A.obj.carrier s))
        (operationInputs (.total f.val) kept) xs).map
          (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort)
      (m _ (((Selected.names U).restrict A.obj).total f
        (Selected.selectArgs (fun s _ => Equiv.refl (A.obj.carrier s)) (.total f.val) kept xs)))
    have recover : ((Selected.names U).restrict A.obj).total f
        (Selected.selectArgs (fun s _ => Equiv.refl (A.obj.carrier s)) (.total f.val) kept xs) =
          A.obj.total f.val xs := ambientSelected_total (U := U) A.obj f.val f.property xs
    rw [recover]
    exact ambientSelected_operation_evaluates support B.obj m (.total f.val) kept xs
      (A.obj.total f.val xs) (original.total f.val xs)
  quantity q xs := by
    let kept := Declaration.ofOperation_quantity_mem q.val q.property
    obtain ⟨xs, rfl⟩ := (Selected.assignmentEquiv
      (fun s _ => Equiv.refl (A.obj.carrier s)) (operationInputs (.quantity q.val) kept)).surjective xs
    change (support.operation (.quantity q.val) kept).Evaluates ((Selected.names V).restrict B.obj)
      (((Selected.selectAssignment (fun s _ => Equiv.refl (A.obj.carrier s))
        (operationInputs (.quantity q.val) kept) xs).map
          (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort)
      (m _ (((Selected.names U).restrict A.obj).quantity q
        (Selected.selectArgs (fun s _ => Equiv.refl (A.obj.carrier s)) (.quantity q.val) kept xs)))
    have recover : ((Selected.names U).restrict A.obj).quantity q
        (Selected.selectArgs (fun s _ => Equiv.refl (A.obj.carrier s)) (.quantity q.val) kept xs) =
          A.obj.quantity q.val xs := ambientSelected_quantity (U := U) A.obj q.val q.property xs
    rw [recover]
    exact ambientSelected_operation_evaluates support B.obj m (.quantity q.val) kept xs
      (A.obj.quantity q.val xs) (original.quantity q.val xs)
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p

variable {R : Type u} [CommRing R]
  {m : P.signature.SortType → ℕ} {n : Q.signature.SortType → ℕ}

/-- The original all-algebra natural reduct evaluates to its actual named
native model, including every selected original Law. -/
private theorem ambientModelSelect_evaluate_native
    (A : NaturalModel R P.theory m) (U : DeclarationContext P)
    (K : Type u) [CommRing K] [Algebra R K] :
    (ambientModelSelect A U).evaluate K = ambientNativeModel (A.evaluate K) U := by
  apply ObjectProperty.FullSubcategory.ext
  exact A.val.toStructure_restrict (Selected.names U) K

/-- Every original independent natural S-linear preserving change restricts
to the original proper context, before any polynomial coefficient image is
chosen. Native primitive preservation and its exact map readback are derived
from the original equations over every coefficient algebra. -/
def ambientSelectedChange (support : RepresentativeSupported I U V)
    {A : NaturalModel R P.theory m} {B : NaturalModel R Q.theory n}
    (H : NaturalLinearPrimitiveChange I A B) :
    NaturalLinearPrimitiveChange support.restrictedInterpretation
      (ambientModelSelect A U) (ambientModelSelect B V) :=
  ⟨ambientSelectedLinearFamily support H.val, fun K _ _ => by
    have native := ambientNativePreserves support (A.evaluate K) (B.evaluate K)
      (H.val.app K) (H.property K)
    let f := eqToHom (ambientModelSelect_evaluate_native A U K) ≫ native.toModelHom ≫
      support.restrictedInterpretation.pullback.map
        (eqToHom (ambientModelSelect_evaluate_native B V K).symm)
    apply (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
    refine ⟨f, ?_⟩
    intro s x
    simp only [f, Model.comp_apply, Model.eqToHom_apply, Interpretation.pullback_map_apply,
      PrimitivePreserves.toModelHom_apply]
    rfl⟩

/-- All original rectangular state matrices and all map values survive on
the retained sorts, including noninvertible changes and zero ranks. -/
theorem ambientSelectedChange_apply (support : RepresentativeSupported I U V)
    {A : NaturalModel R P.theory m} {B : NaturalModel R Q.theory n}
    (H : NaturalLinearPrimitiveChange I A B)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName U)
    (x : Fin (m s.val) → K) :
    (ambientSelectedChange support H).val.app K s x = H.val.app K s.val x := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

/-- Retained sorts are original finite sorts, even when the selected context
is empty; no inhabited-sort premise is used. -/
instance selectedDiagramSortFinite (v : P.shape.Vertex) :
    Finite (Selected.signature (U v)).SortType :=
  Finite.of_injective
    (fun s : (Selected.signature (U v)).SortType => (show (P.signature v).SortType from s.val))
    (fun _ _ same => Subtype.ext same)

/-- Every selected required Law retains its original finite authored name. -/
instance selectedDiagramLawFinite (v : P.shape.Vertex) :
    Finite (Selected.theory (U v)).LawName :=
  Finite.of_injective
    (fun l : (Selected.theory (U v)).LawName => (show P.LawName v from l.val.val))
    (fun _ _ same => Subtype.ext (Subtype.ext same))

/-- Parameters remain independently indexed by their original name and
retained original carrier declaration. -/
abbrev selectedDiagramParameter :=
  {p : P.Parameter // Declaration.sort (P.parameterSort p) ∈ (U (P.parameterVertex p)).declarations}

/-- The parameter keeps its exact original sort and its original retention
witness, without introducing a new carrier or a chosen value. -/
def selectedDiagramParameterSort (p : selectedDiagramParameter P U) :
    (Selected.signature (U (P.parameterVertex p.val))).SortType :=
  ⟨P.parameterSort p.val, p.property⟩

/-- The whole retained coordinate type uses the existing finite primitive,
rectangular matrix and independent parameter coordinates of Definition 8.5. -/
abbrev selectedDiagramCoordinate :=
  PolynomialDiagramCoordinate P.shape (fun v => Selected.signature (U v))
    (fun v => P.rank v ∘ Subtype.val)
    (fun v => (P.degree v).restrict (Selected.names (U v)))
    (fun e => (diagramSelectedEquationEdge P U trees closed e).onSort)
    (selectedDiagramParameter P U) (fun p => P.parameterVertex p.val)
    (selectedDiagramParameterSort P U)

/-- Generic retained primitive coefficients are ordinary original X variables.
The assembled bounded record is built before imposing Laws or root equations;
a finished model is never a generator parameter. -/
def selectedDiagramGenericVertex (v : P.shape.Vertex) :
    CoefficientStructure (MvPolynomial (selectedDiagramCoordinate P U trees closed) k)
      (Selected.signature (U v)) (P.rank v ∘ Subtype.val) :=
  boundedCoefficientStructure ((P.degree v).restrict (Selected.names (U v)))
    (fun i => X (.inl ⟨v, i⟩))

/-- Read an original retained coordinate from the actual generic target
record. Original monomials are read after the established typed input rename;
no separate monomial bijection or truncated evaluation is assumed. -/
def selectedDiagramCoordinateRead : retainedDiagramCoordinates P U →
    MvPolynomial (selectedDiagramCoordinate P U trees closed) k
  | ⟨.inl ⟨v, .inl ⟨f, j, ν⟩⟩, kept⟩ =>
      coeff ν.val (MvPolynomial.rename
        (totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f, kept⟩)
        ((selectedDiagramGenericVertex P U trees closed v).total ⟨f, kept⟩ j))
  | ⟨.inl ⟨v, .inr ⟨q, j, ν⟩⟩, kept⟩ =>
      coeff ν.val (MvPolynomial.rename
        (quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨q, kept⟩)
        ((selectedDiagramGenericVertex P U trees closed v).quantity ⟨q, kept⟩ j))
  | ⟨.inr (.inl ⟨e, s, i, j⟩), kept⟩ => X (.inr (.inl ⟨e, ⟨s, kept.1⟩, i, j⟩))
  | ⟨.inr (.inr ⟨p, j⟩), kept⟩ => X (.inr (.inr ⟨⟨p, kept⟩, j⟩))

/-- Every supported original extra or unit polynomial is substituted into
those same retained actual coordinates. All original output coefficients and
all monomials remain present in the source expression. -/
def selectedDiagramPolynomial (p : MvPolynomial P.Coordinate k)
    (support : (↑p.vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    MvPolynomial (selectedDiagramCoordinate P U trees closed) k :=
  MvPolynomial.bind₁ (selectedDiagramCoordinateRead P U trees closed)
    (retainedPolynomial (retainedDiagramCoordinates P U) p support)

/-- The selected whole polynomial input retains the original finite shape,
all named path equations, every fixed block and inverse identification, all
supported extra and unit conditions, and every retained independent parameter.
Its path typing is proved from the original stored representatives and trees;
no completed target model or relation certificate is an input. -/
def supportedDiagramSpec
    (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
      (U (P.fixedVertex f)).declarations)
    (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
      (U (P.fixedVertex f)).declarations)
    (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
      (U (P.fixedVertex f)).declarations)
    (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    PolynomialDiagramSpec k where
  shape := P.shape
  signature v := Selected.signature (U v)
  sortFinite v := selectedDiagramSortFinite P U v
  totalFinite v := selectedDiagramTotalFinite P v (U v)
  quantityFinite v := selectedDiagramQuantityFinite P v (U v)
  relationEmpty _ := inferInstance
  partialEmpty _ := inferInstance
  LawName v := (Selected.theory (U v)).LawName
  lawFinite v := selectedDiagramLawFinite P U v
  equation v := selectedEquation (U v)
  rank v := P.rank v ∘ Subtype.val
  degree v := (P.degree v).restrict (Selected.names (U v))
  interpretation := diagramSelectedEquationEdge P U trees closed
  relationTyping := diagramSelectedEquationPath_relation P U trees closed
  sharedSorts e := {s | s.val ∈ P.sharedSorts e}
  sharedRanks e s kept := P.sharedRanks e s.val kept
  FixedBlock := P.FixedBlock
  fixedBlockFinite := inferInstance
  fixedVertex := P.fixedVertex
  fixedSignature := P.fixedSignature
  fixedNames f := retainedFixedSubsignature (U (P.fixedVertex f)) (P.fixedNames f)
    (fixedSorts f) (fixedTotals f) (fixedQuantities f)
  fixedRank := P.fixedRank
  fixedRanks f s := P.fixedRanks f s
  fixedData := P.fixedData
  InverseName := P.InverseName
  inverseFinite := inferInstance
  inverseMark := P.inverseMark
  Parameter := selectedDiagramParameter P U
  parameterFinite := inferInstance
  parameterVertex p := P.parameterVertex p.val
  parameterSort := selectedDiagramParameterSort P U
  EquationName := P.EquationName
  equationFinite := inferInstance
  UnitName := P.UnitName
  unitFinite := inferInstance
  extraEquation i := selectedDiagramPolynomial P U trees closed (P.extraEquation i) (extraSupport i)
  unitValue i := selectedDiagramPolynomial P U trees closed (P.unitValue i) (unitSupport i)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

/-- Extract the actual whole retained coordinate array from every original
independent CAN0 object. Primitive coefficients come from its actual bounded
native reduct, rectangular matrices and parameter vectors from the same
original generator and parameter entries. No finished target candidate is input. -/
def selectedDiagramRawCoordinates (D : SemanticDiagram P R) :
    selectedDiagramCoordinate P U trees closed → R
  | .inl ⟨v, i⟩ => (boundedPrimitivePolynomialEquiv
      ((P.degree v).restrict (Selected.names (U v)))).symm
      ⟨(diagramContextModel D U v).val, diagramContextModel_bounded D U v⟩ i
  | .inr (.inl ⟨e, s, i, j⟩) => (D.edge e).val.matrices s.val i j
  | .inr (.inr ⟨p, j⟩) => D.parameters p.val j

/-- Reassembling all retained bounded entries recovers the exact original
named native reduct, including all operations and every output component. -/
theorem selectedDiagramRawCoordinates_vertex (D : SemanticDiagram P R) (v : P.shape.Vertex) :
    (boundedPrimitivePolynomialEquiv ((P.degree v).restrict (Selected.names (U v)))
      (fun i => selectedDiagramRawCoordinates P U trees closed D (.inl ⟨v, i⟩))).val =
        (diagramContextModel D U v).val :=
  congrArg Subtype.val ((boundedPrimitivePolynomialEquiv
    ((P.degree v).restrict (Selected.names (U v)))).apply_symm_apply
      ⟨(diagramContextModel D U v).val, diagramContextModel_bounded D U v⟩)

/-- Evaluation of the actual generic target record is exactly coefficient
extraction of the same original native context reduct. The proof consumes
boundedCoefficientStructure_map and the already established whole readback. -/
theorem selectedDiagramGenericVertex_map (D : SemanticDiagram P R) (v : P.shape.Vertex) :
    (selectedDiagramGenericVertex P U trees closed v).map
      (MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)).toRingHom =
        (diagramContextModel D U v).val.coefficients := by
  unfold selectedDiagramGenericVertex
  rw [← boundedCoefficientStructure_map]
  have values :
      (fun i => (MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)).toRingHom
        (X (.inl ⟨v, i⟩) : MvPolynomial (selectedDiagramCoordinate P U trees closed) k)) =
      (fun i => selectedDiagramRawCoordinates P U trees closed D (.inl ⟨v, i⟩)) := by
    funext i
    exact MvPolynomial.aeval_X _ _
  rw [values]
  have recovered := congrArg NaturalStructure.coefficients
    (selectedDiagramRawCoordinates_vertex P U trees closed D v)
  rw [boundedPrimitivePolynomialEquiv_coefficients] at recovered
  exact recovered

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

omit [Algebra k R] in
/-- Renaming the actual retained total polynomial back to its original typed
input coordinates recovers the entire original polynomial and output entry. -/
theorem selectedTotal_rename_recover (v : P.shape.Vertex)
    (A : NaturalStructure R (P.signature v) (P.rank v))
    (f : (Selected.signature (U v)).Total)
    (j : Fin (P.rank v ((P.signature v).totalArity f.val).output)) :
    MvPolynomial.rename (totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) f)
      ((A.restrict (Selected.names (U v))).coefficients.total f j) = A.coefficients.total f.val j := by
  rw [NaturalStructure.coefficients_restrict_total, MvPolynomial.rename_rename]
  have inverse : (⇑(totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) f) ∘
      ⇑(totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) f).symm) = id := by
    funext x
    exact Equiv.apply_symm_apply _ x
  change MvPolynomial.rename
      (⇑(totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) f) ∘
        ⇑(totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) f).symm)
      (A.coefficients.total f.val j) = A.coefficients.total f.val j
  calc
    _ = MvPolynomial.rename id (A.coefficients.total f.val j) :=
      congrArg (fun e => MvPolynomial.rename e (A.coefficients.total f.val j)) inverse
    _ = _ := MvPolynomial.rename_id_apply _

omit [Algebra k R] in
/-- The same exact input-coordinate recovery applies to every retained
quantity polynomial, including nonlinear quantities and all output entries. -/
theorem selectedQuantity_rename_recover (v : P.shape.Vertex)
    (A : NaturalStructure R (P.signature v) (P.rank v))
    (q : (Selected.signature (U v)).Quantity)
    (j : Fin (P.rank v ((P.signature v).quantityArity q.val).output)) :
    MvPolynomial.rename (quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) q)
      ((A.restrict (Selected.names (U v))).coefficients.quantity q j) = A.coefficients.quantity q.val j := by
  rw [NaturalStructure.coefficients_restrict_quantity, MvPolynomial.rename_rename]
  have inverse : (⇑(quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) q) ∘
      ⇑(quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) q).symm) = id := by
    funext x
    exact Equiv.apply_symm_apply _ x
  change MvPolynomial.rename
      (⇑(quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) q) ∘
        ⇑(quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) q).symm)
      (A.coefficients.quantity q.val j) = A.coefficients.quantity q.val j
  calc
    _ = MvPolynomial.rename id (A.coefficients.quantity q.val j) :=
      congrArg (fun e => MvPolynomial.rename e (A.coefficients.quantity q.val j)) inverse
    _ = _ := MvPolynomial.rename_id_apply _

/-- Coefficient evaluation and input renaming commute before any concrete
record or whole-diagram fields are expanded. This is used for both primitive tags. -/
private theorem coefficientRename_evaluate {A B I J : Type u} [CommRing A] [CommRing B]
    (b : A →+* B) (e : I → J) (p : MvPolynomial I A) (ν : J →₀ ℕ) :
    b (coeff ν (MvPolynomial.rename e p)) = coeff ν (MvPolynomial.rename e (MvPolynomial.map b p)) := by
  calc
    _ = coeff ν (MvPolynomial.map b (MvPolynomial.rename e p)) := (MvPolynomial.coeff_map b _ ν).symm
    _ = _ := congrArg (coeff ν) (MvPolynomial.map_rename b e p)

/-- The actual generic target readback evaluates to each exact original
retained scalar, for every independently supplied original whole diagram.
This is the full vertex/matrix/parameter coordinate square before extra or
unit equations are tested. -/
theorem selectedDiagramCoordinateRead_aeval (D : SemanticDiagram P R)
    (c : retainedDiagramCoordinates P U) :
    MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)
      (selectedDiagramCoordinateRead P U trees closed c) = D.toNaturalDiagramData.coordinates c.val := by
  rcases c with ⟨c, kept⟩
  rcases c with ⟨v, i⟩ | (⟨e, s, i, j⟩ | ⟨p, j⟩)
  · rcases i with ⟨f, j, ν⟩ | ⟨q, j, ν⟩
    · let b : MvPolynomial (selectedDiagramCoordinate P U trees closed) k →+* R :=
        (MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)).toRingHom
      let e := totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f, kept⟩
      have evaluated := coefficientRename_evaluate b e
        ((selectedDiagramGenericVertex P U trees closed v).total ⟨f, kept⟩ j) ν.val
      have native := congrArg (fun C : CoefficientStructure R (Selected.signature (U v))
          (P.rank v ∘ Subtype.val) => C.total ⟨f, kept⟩ j)
        (selectedDiagramGenericVertex_map P U trees closed D v)
      have recovered := selectedTotal_rename_recover P U v (D.models v).val ⟨f, kept⟩ j
      change b (coeff ν.val (MvPolynomial.rename e
        ((selectedDiagramGenericVertex P U trees closed v).total ⟨f, kept⟩ j))) =
          coeff ν.val ((D.models v).val.coefficients.total f j)
      exact evaluated.trans ((congrArg
        (fun p => coeff ν.val (MvPolynomial.rename e p)) native).trans
          (congrArg (coeff ν.val) recovered))
    · let b : MvPolynomial (selectedDiagramCoordinate P U trees closed) k →+* R :=
        (MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)).toRingHom
      let e := quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨q, kept⟩
      have evaluated := coefficientRename_evaluate b e
        ((selectedDiagramGenericVertex P U trees closed v).quantity ⟨q, kept⟩ j) ν.val
      have native := congrArg (fun C : CoefficientStructure R (Selected.signature (U v))
          (P.rank v ∘ Subtype.val) => C.quantity ⟨q, kept⟩ j)
        (selectedDiagramGenericVertex_map P U trees closed D v)
      have recovered := selectedQuantity_rename_recover P U v (D.models v).val ⟨q, kept⟩ j
      change b (coeff ν.val (MvPolynomial.rename e
        ((selectedDiagramGenericVertex P U trees closed v).quantity ⟨q, kept⟩ j))) =
          coeff ν.val ((D.models v).val.coefficients.quantity q j)
      exact evaluated.trans ((congrArg
        (fun p => coeff ν.val (MvPolynomial.rename e p)) native).trans
          (congrArg (coeff ν.val) recovered))
  · have scalar := @MvPolynomial.aeval_X k R (selectedDiagramCoordinate P U trees closed)
      (inferInstance : CommSemiring k) (inferInstance : CommSemiring R)
      (inferInstance : Algebra k R) (selectedDiagramRawCoordinates P U trees closed D)
      (show selectedDiagramCoordinate P U trees closed from .inr (.inl ⟨e, ⟨s, kept.1⟩, i, j⟩))
    exact scalar
  · have scalar := @MvPolynomial.aeval_X k R (selectedDiagramCoordinate P U trees closed)
      (inferInstance : CommSemiring k) (inferInstance : CommSemiring R)
      (inferInstance : Algebra k R) (selectedDiagramRawCoordinates P U trees closed D)
      (show selectedDiagramCoordinate P U trees closed from .inr (.inr ⟨⟨p, kept⟩, j⟩))
    exact scalar

/-- Every supported original polynomial has precisely the same value on the
actual whole target array. In particular this single evaluator identity
retains all original extra equations, unit tests and inverse-variable values. -/
theorem selectedDiagramPolynomial_aeval (D : SemanticDiagram P R)
    (p : MvPolynomial P.Coordinate k)
    (support : (↑p.vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)
      (selectedDiagramPolynomial P U trees closed p support) =
        MvPolynomial.aeval D.toNaturalDiagramData.coordinates p := by
  unfold selectedDiagramPolynomial
  rw [MvPolynomial.aeval_bind₁]
  have values := funext (selectedDiagramCoordinateRead_aeval P U trees closed D)
  rw [values, retainedPolynomial_aeval]

/-- The actual original whole diagram supplies the zero of every original
extra condition after the supported context action. -/
theorem selectedDiagram_extraEquation (D : SemanticDiagram P R) (i : P.EquationName)
    (support : (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)
      (selectedDiagramPolynomial P U trees closed (P.extraEquation i) support) = 0 :=
  (selectedDiagramPolynomial_aeval P U trees closed D (P.extraEquation i) support).trans (D.equations i)

/-- The original unit remains a unit by the same full coordinate readback,
without assuming arbitrary coordinate polynomials invariant under GL changes. -/
theorem selectedDiagram_unitValue (D : SemanticDiagram P R) (i : P.UnitName)
    (support : (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    IsUnit (MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)
      (selectedDiagramPolynomial P U trees closed (P.unitValue i) support)) := by
  rw [selectedDiagramPolynomial_aeval]
  exact D.units i

/-- Context extraction retains the original inverse variable because its
actual unit scalar is identical. This does not identify inverse variables
after an arbitrary independent basis comparison. -/
theorem selectedDiagram_unitInverse (D : SemanticDiagram P R) (i : P.UnitName)
    (support : (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    D.toCandidate.unitInverse i * MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)
      (selectedDiagramPolynomial P U trees closed (P.unitValue i) support) = 1 := by
  rw [selectedDiagramPolynomial_aeval]
  exact D.toCandidate.unitEquation i

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

/-- The actual original generator's arbitrary all-algebra preserving map
restricts through its original stored representative and is then retyped to
the selected literal polynomial equations, using the same original state family. -/
def diagramContextChange (D : SemanticDiagram P R) (e : P.shape.Edge) :=
  let support : RepresentativeSupported (diagramRepresentative e) (U e.1) (U e.2.1) :=
    closed.representative (Quiver.Hom.toPath e.2.2)
  selectedEquationChange (U e.1) (U e.2.1) (diagramSelectedEdge P U trees closed e)
    (ambientSelectedChange support
      (diagramAmbientChange D e))

/-- The complete retained natural map is the same original generator map,
including all rectangular entries, noninvertible maps and rank-zero carriers. -/
theorem diagramContextChange_apply (D : SemanticDiagram P R) (e : P.shape.Edge)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName (U e.1))
    (x : Fin (P.rank e.1 s.val) → K) :
    (diagramContextChange P U trees closed D e).val.app K s x = (D.edge e).val.app K s.val x := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

/-- The complete raw finite-diagram context action commutes with every
original coefficient homomorphism, before Law or root domains are imposed.
All retained primitive coefficients, every full rectangular matrix entry and
all independent parameter entries occur in this one whole-coordinate square. -/
theorem selectedDiagramRawCoordinates_baseChange (D : SemanticDiagram P R) (b : R →ₐ[k] S) :
    selectedDiagramRawCoordinates P U trees closed ((semanticDiagramCoefficientFunctor b).obj D) =
      fun c => b (selectedDiagramRawCoordinates P U trees closed D c) := by
  funext c
  rcases c with ⟨v, i⟩ | (⟨e, s, i, j⟩ | ⟨p, j⟩)
  · rcases i with ⟨f, j, ν⟩ | ⟨q, j, ν⟩
    · change coeff ν.val
        (((((semanticDiagramCoefficientFunctor b).obj D).models v).val.restrict
          (Selected.names (U v))).coefficients.total f j) =
        b (coeff ν.val (((D.models v).val.restrict (Selected.names (U v))).coefficients.total f j))
      rw [semanticDiagramCoefficientFunctor_models]
      change coeff ν.val ((((D.models v).val.baseChange b.toRingHom).restrict
        (Selected.names (U v))).coefficients.total f j) = _
      rw [← NaturalStructure.restrict_baseChange, NaturalStructure.coefficients_baseChange]
      exact MvPolynomial.coeff_map b.toRingHom _ ν.val
    · change coeff ν.val
        (((((semanticDiagramCoefficientFunctor b).obj D).models v).val.restrict
          (Selected.names (U v))).coefficients.quantity q j) =
        b (coeff ν.val (((D.models v).val.restrict (Selected.names (U v))).coefficients.quantity q j))
      rw [semanticDiagramCoefficientFunctor_models]
      change coeff ν.val ((((D.models v).val.baseChange b.toRingHom).restrict
        (Selected.names (U v))).coefficients.quantity q j) = _
      rw [← NaturalStructure.restrict_baseChange, NaturalStructure.coefficients_baseChange]
      exact MvPolynomial.coeff_map b.toRingHom _ ν.val
  · change ((((semanticDiagramCoefficientFunctor b).obj D).edge e).val.matrices s.val i j) = _
    rw [semanticDiagramCoefficientFunctor_edges, NaturalLinearStateFamily.matrices_semanticBaseChange]
    rfl
  · exact semanticDiagramCoefficientFunctor_parameters b D p.val j

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Every original independent whole object gives the actual retained
natural models and all preserving generator maps, with the original degree,
shared-sort and independent parameter data. This is existing NaturalDiagramData,
constructed before imposing its path, fixed or extra conditions. -/
def diagramContextNaturalData (D : SemanticDiagram P R) : NaturalDiagramData Qctx R where
  models v := selectedEquationModel (U v) (diagramContextModel D U v)
  bounds v := diagramContextModel_bounded D U v
  edge e := diagramContextChange P U trees closed D e
  shared e := by
    intro K inst alg s kept x j
    exact D.shared e K s.val kept x j
  parameters p := D.parameters p.val

/-- Generic extraction of the whole retained native diagram reads exactly
the same complete raw coordinate array already extracted from the original
object. No scalar or vertex coordinate is replaced by a finished model. -/
theorem diagramContextNaturalData_coordinates (D : SemanticDiagram P R) :
    (diagramContextNaturalData P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).coordinates =
      selectedDiagramRawCoordinates P U trees closed D := by
  funext c
  rcases c with ⟨v, i⟩ | (⟨e, s, i, j⟩ | ⟨p, j⟩) <;> rfl

/-- Each retained finite path keeps its exact original sort action after
forgetting only the retention witnesses. The original path may have any length. -/
theorem diagramContextPathSort {a b : P.shape.Vertex} (p : Quiver.Path a b)
    (s : Selected.SortName (U a)) :
    (((Qctx).pathInterpretation p).onSort s).val = (P.pathInterpretation p).onSort s.val := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    change (P.interpretation ⟨b, c, e⟩).onSort (((Qctx).pathInterpretation p).onSort s).val =
      (P.interpretation ⟨b, c, e⟩).onSort ((P.pathInterpretation p).onSort s.val)
    exact congrArg (P.interpretation ⟨b, c, e⟩).onSort ih

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}

/-- Original path-family evaluation at the empty path is the same full state. -/
private theorem naturalPathFamily_nil_app (D : NaturalDiagramData P R)
    (a : P.shape.Vertex) (K : Type u) [CommRing K] [Algebra R K]
    (s : (P.signature a).SortType) (x : Fin (P.rank a s) → K) :
    (D.pathFamily (Quiver.Path.nil : Quiver.Path a a)).app K s x = x := rfl

/-- Original path-family evaluation appends the exact original generator
map at the original intermediate sort, without rechoosing a representative. -/
private theorem naturalPathFamily_cons_app (D : NaturalDiagramData P R)
    {a b c : P.shape.Vertex} (p : Quiver.Path a b) (e : b ⟶ c)
    (K : Type u) [CommRing K] [Algebra R K]
    (s : (P.signature a).SortType) (x : Fin (P.rank a s) → K) :
    (D.pathFamily (p.cons e)).app K s x =
      (D.edge ⟨b, c, e⟩).val.app K ((P.pathInterpretation p).onSort s) ((D.pathFamily p).app K s x) := rfl

/-- A dependent original state family commutes with its prescribed source
sort equality and the induced input/output rank casts. This proof is purely
typed transport and does not infer ranks from linear invertibility. -/
private theorem stateFamily_sortCast {σ τ : Type u} {f : σ → τ}
    {m : σ → ℕ} {n : τ → ℕ} (H : NaturalLinearStateFamily R f m n)
    {s t : σ} (same : s = t) (K : Type u) [CommRing K] [Algebra R K]
    (x : Fin (m s) → K) :
    cast (congrArg (fun z => Fin (n (f z)) → K) same) (H.app K s x) =
      H.app K t (cast (congrArg (fun z => Fin (m z) → K) same) x) := by
  cases same
  rfl

/-- Whole vector readbacks transfer a relation with its original rank
transport. Equality proofs are identified only after their actual source
and target ranks are fixed, so zero rings impose no new rank condition. -/
private theorem vectorRelation_of_castReadback {K : Type u}
    {n₀ n₁ m₀ m₁ : ℕ} (q₀ : n₀ = m₀) (q₁ : n₁ = m₁)
    (q : n₀ = n₁) (old : m₀ = m₁)
    (a : Fin n₀ → K) (b : Fin n₁ → K) (c : Fin m₀ → K) (d : Fin m₁ → K)
    (left : cast (congrArg (fun n => Fin n → K) q₀) a = c)
    (right : cast (congrArg (fun n => Fin n → K) q₁) b = d)
    (relation : ∀ j, c j = d (Fin.cast old j)) :
    ∀ j, a j = b (Fin.cast q j) := by
  cases q₀
  cases q₁
  cases left
  cases right
  exact relation

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (D : SemanticDiagram P R)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "Dctx" => diagramContextNaturalData P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D

/-- Every entire retained path state map is the exact original path map,
transported only by the original sort readback and its prescribed rank cast.
This includes arbitrary path lengths and the empty-path identity. -/
theorem diagramContextPathFamily_app {a b : P.shape.Vertex} (p : Quiver.Path a b)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName (U a))
    (x : Fin (P.rank a s.val) → K) :
    cast (congrArg (fun t => Fin (P.rank b t) → K)
      (diagramContextPathSort P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport p s))
        (((Dctx).pathFamily p).app K s x) = (D.toNaturalDiagramData.pathFamily p).app K s.val x := by
  induction p with
  | nil =>
    rw [naturalPathFamily_nil_app, naturalPathFamily_nil_app]
    rfl
  | @cons b c p e ih =>
    rw [naturalPathFamily_cons_app, naturalPathFamily_cons_app]
    change cast (congrArg (fun t => Fin (P.rank c ((P.interpretation ⟨b, c, e⟩).onSort t)) → K)
      (diagramContextPathSort P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport p s))
        ((D.edge ⟨b, c, e⟩).val.app K (((Qctx).pathInterpretation p).onSort s).val
          (((Dctx).pathFamily p).app K s x)) =
      (D.edge ⟨b, c, e⟩).val.app K ((P.pathInterpretation p).onSort s.val)
        ((D.toNaturalDiagramData.pathFamily p).app K s.val x)
    rw [stateFamily_sortCast (D.edge ⟨b, c, e⟩).val
      (diagramContextPathSort P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport p s) K _, ih]

/-- Every independent original whole diagram restricts to the actual finite
selected input. All original path relations, fixed reducts, extra equations
and unit tests are proved from the original data; no completed target object
or preservation certificate is supplied as an additional premise. -/
def diagramContextSemantic : SemanticDiagram Qctx R where
  toNaturalDiagramData := Dctx
  relations r K _ _ s x j := by
    exact vectorRelation_of_castReadback
      (congrArg (P.rank (P.shape.target r))
        (diagramContextPathSort P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
          (P.shape.left r) s))
      (congrArg (P.rank (P.shape.target r))
        (diagramContextPathSort P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
          (P.shape.right r) s))
      (congrArg ((Qctx).rank (P.shape.target r)) (congrFun ((Qctx).relationTyping r).onSort_eq s))
      (congrArg (P.rank (P.shape.target r)) (congrFun (P.relationTyping r).onSort_eq s.val))
      (((Dctx).pathFamily (P.shape.left r)).app K s x)
      (((Dctx).pathFamily (P.shape.right r)).app K s x)
      ((D.toNaturalDiagramData.pathFamily (P.shape.left r)).app K s.val x)
      ((D.toNaturalDiagramData.pathFamily (P.shape.right r)).app K s.val x)
      (diagramContextPathFamily_app P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
        D (P.shape.left r) K s x)
      (diagramContextPathFamily_app P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
        D (P.shape.right r) K s x)
      (D.relations r K s.val x) j
  fixed f K _ _ := by
    change (retainedFixedNames (U (P.fixedVertex f)) (P.fixedNames f).val
      (fixedSorts f) (fixedTotals f) (fixedQuantities f)).restrict
        (((D.models (P.fixedVertex f)).val.restrict (Selected.names (U (P.fixedVertex f)))).toStructure K) = _
    rw [NaturalStructure.toStructure_restrict, SignatureNames_restrict_comp]
    exact D.fixed f K
  equations i := by
    change MvPolynomial.aeval (Dctx).coordinates
      (selectedDiagramPolynomial P U trees closed (P.extraEquation i) (extraSupport i)) = 0
    rw [diagramContextNaturalData_coordinates]
    exact selectedDiagram_extraEquation P U trees closed D i (extraSupport i)
  units i := by
    change IsUnit (MvPolynomial.aeval (Dctx).coordinates
      (selectedDiagramPolynomial P U trees closed (P.unitValue i) (unitSupport i)))
    rw [diagramContextNaturalData_coordinates]
    exact selectedDiagram_unitValue P U trees closed D i (unitSupport i)

/-- The original extraction equivalence returns the complete context
candidate of every independently supplied whole semantic object. Its target
is generated from primitive arrays and scalar entries, not assumed as input. -/
def diagramContextCandidate : CandidateDiagram Qctx R :=
  (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).toCandidate

/-- Whole target evaluation recovers that same independently constructed
context semantic diagram, including its full root conditions and all paths. -/
theorem diagramContextCandidate_evaluate :
    (diagramContextCandidate P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).toSemantic =
      diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D :=
  (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).toCandidate_toSemantic

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialMixedTerminalExamples

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals SetTotalIsoExamples

/-- The existing Boolean theory has the original empty relation vocabulary. -/
instance booleanRelationEmpty : IsEmpty booleanTheory.signature.Rel :=
  inferInstanceAs (IsEmpty Empty)

/-- The existing Boolean theory has the original empty partial-operation vocabulary. -/
instance booleanPartialEmpty : IsEmpty booleanTheory.signature.Partial :=
  inferInstanceAs (IsEmpty Empty)

/-- The original two-sort quotient theory lies in the full polynomial
subcategory; its sort-swapping isomorphism is reused without a second theory. -/
def polynomialBooleanTheory : PolynomialTheory :=
  ⟨booleanTheory, inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩

/-- The original nonidentity sort swap is the same actual theory isomorphism
in the polynomial subcategory, with its previously proved quotient inverse. -/
def polynomialTheorySwap : polynomialBooleanTheory ≅ polynomialBooleanTheory :=
  ObjectProperty.isoMk _ theorySwap

/-- Independent rank-one natural carriers at both original sorts. There are
no primitive symbols in this existing theory; the state maps are still genuine
all-algebra linear families, rather than maps only on integer points. -/
def booleanNaturalModel (R : Type) [CommRing R] :
    NaturalModel R booleanTheory (fun _ => 1) :=
  ⟨{ total := fun f => nomatch f
     quantity := fun q => nomatch q }, fun _ _ _ l => nomatch l⟩

/-- The original independent natural model is an actual polynomial total object. -/
def booleanNaturalTotal (R : Type) [CommRing R] : TotalCategory (polynomialTotalSemantics R) :=
  ⟨polynomialBooleanTheory, ⟨fun _ => 1, booleanNaturalModel R⟩⟩

/-- Every original sort has the specified scalar linear map on every algebra,
retaining the original nonidentity sort map in its family type. -/
def scalarFamily {R : Type} [CommRing R] (i : Interpretation booleanTheory booleanTheory) (c : R) :
    NaturalLinearStateFamily R i.onSort (fun _ => 1) (fun _ => 1) :=
  fun _ => {
    app K _ _ := (algebraMap R K c) • (LinearMap.id :
      (ULift (Fin 1) → K) →ₗ[K] (ULift (Fin 1) → K))
    naturality f x j := by
      change f (algebraMap R _ c * x j) = algebraMap R _ c * f (x j)
      rw [map_mul, f.commutes] }

/-- Each scalar family preserves the original empty primitive vocabulary.
The input translation itself remains arbitrary, and may swap the two sorts. -/
def scalarChange {R : Type} [CommRing R] (i : Interpretation booleanTheory booleanTheory) (c : R) :
    NaturalLinearPrimitiveChange i (booleanNaturalModel R) (booleanNaturalModel R) :=
  ⟨scalarFamily i c, fun _ _ _ => {
    total f := nomatch f
    quantity q := nomatch q
    relation r := nomatch r
    partialDomain p := nomatch p
    partialValue p := nomatch p }⟩

/-- These actual mixed arrows retain their original scalar maps, interpreted
through the existing all-Hom correspondence of natural polynomial models. -/
def scalarTotalChange {R : Type} [CommRing R]
    (i : Interpretation booleanTheory booleanTheory) (c : R) :
    booleanNaturalTotal R ⟶ booleanNaturalTotal R :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation i),
    naturalChangeHomEquiv i (booleanNaturalModel R) (booleanNaturalModel R) (scalarChange i c)⟩

/-- A shared abstract two-step native equation is enough to compare the actual
polynomial total composites. Their common κ remains present and is cancelled
only after the native equation, avoiding concrete pseudofunctor expansion. -/
private theorem sameBase_square {J : Type u} [Category J]
    (F : TheorySemantics J) (T : J) (A : F.obj ⟨Opposite.op T⟩) (u v : T ⟶ T)
    (a h : A ⟶ (F.map u.op.toLoc).toFunctor.obj A)
    (b k : A ⟶ (F.map v.op.toLoc).toFunctor.obj A)
    (square : a ≫ (F.map u.op.toLoc).toFunctor.map k =
      h ≫ (F.map u.op.toLoc).toFunctor.map b) :
    let X : TotalCategory F := ⟨T, A⟩
    let mkU := fun f : A ⟶ (F.map u.op.toLoc).toFunctor.obj A =>
      (⟨u, f⟩ : X ⟶ X)
    let mkV := fun f : A ⟶ (F.map v.op.toLoc).toFunctor.obj A =>
      (⟨v, f⟩ : X ⟶ X)
    @CategoryStruct.comp (TotalCategory F) inferInstance X X X (mkU a) (mkV k) =
      @CategoryStruct.comp (TotalCategory F) inferInstance X X X (mkU h) (mkV b) := by
  let X : TotalCategory F := ⟨T, A⟩
  let mkU := fun f : A ⟶ (F.map u.op.toLoc).toFunctor.obj A =>
    (⟨u, f⟩ : X ⟶ X)
  let mkV := fun f : A ⟶ (F.map v.op.toLoc).toFunctor.obj A =>
    (⟨v, f⟩ : X ⟶ X)
  let compose := @CategoryStruct.comp (TotalCategory F) inferInstance X X X
  change compose (mkU a) (mkV k) = compose (mkU h) (mkV b)
  apply Pseudofunctor.CoGrothendieck.Hom.ext (compose (mkU a) (mkV k))
    (compose (mkU h) (mkV b)) rfl
  simp only [eqToHom_refl, Category.comp_id]
  change a ≫ ((F.map u.op.toLoc).toFunctor.map k ≫ _) =
    h ≫ ((F.map u.op.toLoc).toFunctor.map b ≫ _)
  rw [← Category.assoc, ← Category.assoc, square]

end SHIGURE.ConstrainedChanges.PolynomialMixedTerminalExamples

namespace SHIGURE.ConstrainedChanges.PolynomialMixedTerminalExamples

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals SetTotalIsoExamples

/-- Any original unit gives an actual native model isomorphism along the
nonidentity quotient sort swap. Both linear families are supplied explicitly. -/
def scalarSwapIso {R : Type} [CommRing R] (c : Rˣ) :
    (⟨fun _ => 1, booleanNaturalModel R⟩ : NaturalModels R booleanTheory) ≅
      ((polynomialTotalSemantics R).map polynomialTheorySwap.hom.op.toLoc).toFunctor.obj
        ⟨fun _ => 1, booleanNaturalModel R⟩ where
  hom := naturalChangeHomEquiv swapInterpretation (booleanNaturalModel R) (booleanNaturalModel R)
    (scalarChange swapInterpretation (c : R))
  inv := ⟨scalarFamily (Interpretation.identity booleanTheory) ((c⁻¹ : Rˣ) : R), fun _ _ _ => {
    total f := nomatch f
    quantity q := nomatch q
    relation r := nomatch r
    partialDomain p := nomatch p
    partialValue p := nomatch p }⟩
  hom_inv_id := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    funext j
    change algebraMap R K (↑(c⁻¹) : R) * (algebraMap R K (c : R) * x j) = x j
    rw [← mul_assoc, ← map_mul, c.inv_mul, map_one, one_mul]
  inv_hom_id := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    funext j
    change algebraMap R K (c : R) * (algebraMap R K (↑(c⁻¹) : R) * x j) = x j
    rw [← mul_assoc, ← map_mul, c.mul_inv, map_one, one_mul]

/-- Each endpoint has the original nonidentity theory isomorphism and its
independently specified native linear isomorphism. -/
def scalarEndpoint {R : Type} [CommRing R] (c : Rˣ) :
    TotalEndpointIso (polynomialTotalSemantics R) (booleanNaturalTotal R) (booleanNaturalTotal R) :=
  ⟨polynomialTheorySwap, scalarSwapIso c⟩

/-- The original scalar units give whole native-category isomorphisms
at identity theory as well, with explicitly constructed inverse families. -/
def scalarNativeIso {R : Type} [CommRing R] (c : Rˣ) :
    (⟨fun _ => 1, booleanNaturalModel R⟩ : NaturalModels R booleanTheory) ≅
      ⟨fun _ => 1, booleanNaturalModel R⟩ :=
  naturalModelCategoryIso {
    hom := scalarFamily (Interpretation.identity booleanTheory) (c : R)
    inv := scalarFamily (Interpretation.identity booleanTheory) (↑(c⁻¹) : R)
    hom_inv_id := by
      apply NaturalLinearStateFamily.ext
      intro K inst alg s x
      funext j
      change algebraMap R K (↑(c⁻¹) : R) * (algebraMap R K (c : R) * x j) = x j
      rw [← mul_assoc, ← map_mul, c.inv_mul, map_one, one_mul]
    inv_hom_id := by
      apply NaturalLinearStateFamily.ext
      intro K inst alg s x
      funext j
      change algebraMap R K (c : R) * (algebraMap R K (↑(c⁻¹) : R) * x j) = x j
      rw [← mul_assoc, ← map_mul, c.mul_inv, map_one, one_mul]
    total_comm _ _ _ f := nomatch f
    quantity_comm _ _ _ q := nomatch q }

/-- The target endpoint uses the actual native unit η of identity theory. -/
def scalarIdentityEndpoint {R : Type} [CommRing R] (c : Rˣ) :
    TotalEndpointIso (polynomialTotalSemantics R) (booleanNaturalTotal R) (booleanNaturalTotal R) where
  theoryIso := Iso.refl _
  stateIso := scalarNativeIso c ≪≫
    (polynomialCoefficientFamily.theoryUnit (CommRingCat.of R) polynomialBooleanTheory).app
      ⟨fun _ => 1, booleanNaturalModel R⟩

/-- Actual row composition reads the two original native carrier maps.
The category structure is the one stored in the owning polynomial row. -/
private theorem polynomialRow_comp_apply {R : Type} [CommRing R] (T : PolynomialTheory.{0})
    {A B C : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩}
    (f : A ⟶ B) (g : B ⟶ C)
    (K : Type) [CommRing K] [Algebra R K] (s : T.obj.signature.SortType)
    (x : Fin (A.1 s) → K) :
    (@CategoryStruct.comp ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩)
      ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩).str.toCategoryStruct A B C f g).val.app K s x =
      g.val.app K s (f.val.app K s x) := rfl

/-- Equality transport in the actual stored row reads only its prescribed
original rank cast, independently of the model's natural operation fields. -/
private theorem polynomialRow_eqToHom_apply {R : Type} [CommRing R] (T : PolynomialTheory.{0})
    {A B : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩} (same : A = B)
    (K : Type) [CommRing K] [Algebra R K] (s : T.obj.signature.SortType)
    (x : Fin (A.1 s) → K) :
    (@eqToHom ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩)
      ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩).str.toCategoryStruct A B same).val.app K s x =
      cast (congrArg (fun M : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩ =>
        Fin (M.1 s) → K) same) x := by
  cases same
  rfl

/-- The actual quotient sort-swap pullback reads the original state map
at the translated original sort, using the owning general pullback API. -/
private theorem swapPullback_apply {R : Type} [CommRing R]
    {A B : NaturalModels R booleanTheory} (f : A ⟶ B)
    (K : Type) [CommRing K] [Algebra R K] (s : Bool)
    (x : Fin (A.1 (Bool.not s)) → K) :
    (((polynomialTotalSemantics R).map polynomialTheorySwap.hom.op.toLoc).toFunctor.map f).val.app K s x =
      f.val.app K (Bool.not s) x := by
  change ((interpretationPullbackFunctor swapInterpretation).map f).val.app K s x = _
  exact interpretationPullbackFunctor_map_apply swapInterpretation f K s x

/-- The identity endpoint's original native unit η has the prescribed rank
cast and adds no scalar to the independently supplied original family. -/
private theorem scalarIdentityEndpoint_hom_apply {R : Type} [CommRing R] (c : Rˣ)
    (K : Type) [CommRing K] [Algebra R K] (s : Bool) (x : Fin 1 → K) :
    (scalarIdentityEndpoint c).stateIso.hom.val.app K s x =
      (scalarFamily (Interpretation.identity booleanTheory) (c : R)).app K s x := by
  simp only [scalarIdentityEndpoint, Iso.trans_hom, Iso.app_hom,
    polynomialCoefficientFamily_theoryUnit, eqToIso.hom, eqToHom_app,
    polynomialRow_comp_apply (R := R) polynomialBooleanTheory,
    polynomialRow_eqToHom_apply (R := R) polynomialBooleanTheory, cast_eq]
  rfl

/-- Equality of arrows in the actual stored polynomial row is detected
by all original carrier maps. Source and target arrows remain opaque variables. -/
private theorem polynomialRow_hom_ext {R : Type} [CommRing R] (T : PolynomialTheory.{0})
    {A B : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩} {f g : A ⟶ B}
    (values : ∀ (K : Type) [CommRing K] [Algebra R K] (s : T.obj.signature.SortType)
      (x : Fin (A.1 s) → K), f.val.app K s x = g.val.app K s x) : f = g := by
  apply Subtype.ext
  exact NaturalLinearStateFamily.ext values

/-- Construct the original two-step total square from its all-algebra
native point equation. The coefficient ring, theory, models, quotient arrows
and native maps are variables while the full Hom and common κ proof is checked. -/
private theorem polynomialRow_twoStepSquare {R : Type} [CommRing R]
    (T : PolynomialTheory.{0}) (A : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩)
    (u v : T ⟶ T)
    (a h : A ⟶ ((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.obj A)
    (b k : A ⟶ ((polynomialTotalSemantics R).map v.op.toLoc).toFunctor.obj A)
    (points : ∀ (K : Type) [CommRing K] [Algebra R K] (s : T.obj.signature.SortType)
      (x : Fin (A.1 s) → K),
      (((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.map k).val.app K s (a.val.app K s x) =
        (((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.map b).val.app K s (h.val.app K s x)) :
    let X : TotalCategory (polynomialTotalSemantics R) := ⟨T, A⟩
    @CategoryStruct.comp (TotalCategory (polynomialTotalSemantics R)) inferInstance X X X
      (⟨u,a⟩ : X ⟶ X) (⟨v,k⟩ : X ⟶ X) =
    @CategoryStruct.comp (TotalCategory (polynomialTotalSemantics R)) inferInstance X X X
      (⟨u,h⟩ : X ⟶ X) (⟨v,b⟩ : X ⟶ X) := by
  apply sameBase_square (polynomialTotalSemantics R) T A u v a h b k
  apply polynomialRow_hom_ext T
  intro K inst alg s x
  exact (polynomialRow_comp_apply T a
    (((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.map k) K s x).trans
      ((points K s x).trans (polynomialRow_comp_apply T h
        (((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.map b) K s x).symm)

/-- The same generic two-step result with the original four whole Hom
heads as its conclusion. Base equalities are eliminated while all arrows and
models are variables, so concrete applications never rebuild Hom records. -/
private theorem polynomialRow_wholeHomSquare {R : Type} [CommRing R]
    {X : TotalCategory (polynomialTotalSemantics R)} (a h b k : X ⟶ X)
    (sameSource : a.base = h.base) (sameTarget : k.base = b.base)
    (points : ∀ (K : Type) [CommRing K] [Algebra R K] (s : X.base.obj.signature.SortType)
      (x : Fin (X.fiber.1 s) → K),
      HEq ((((polynomialTotalSemantics R).map a.base.op.toLoc).toFunctor.map k.fiber).val.app K s
        (a.fiber.val.app K s x))
        ((((polynomialTotalSemantics R).map h.base.op.toLoc).toFunctor.map b.fiber).val.app K s
          (h.fiber.val.app K s x))) : a ≫ k = h ≫ b := by
  rcases X with ⟨T,A⟩
  rcases a with ⟨u,a⟩
  rcases h with ⟨u',h⟩
  rcases k with ⟨v,k⟩
  rcases b with ⟨v',b⟩
  change u = u' at sameSource
  change v = v' at sameTarget
  cases sameSource
  cases sameTarget
  apply polynomialRow_twoStepSquare T A u v a h b k
  intro K inst alg s x
  exact eq_of_heq (points K s x)

/-- The source negates and the target is identity, at their same original
rank-one endpoint carriers. The source theory comparison swaps the two original sorts. -/
def comparisons : TotalComparisonData (polynomialTotalSemantics ℤ)
    (booleanNaturalTotal ℤ) (booleanNaturalTotal ℤ) (booleanNaturalTotal ℤ) (booleanNaturalTotal ℤ) :=
  ⟨scalarEndpoint (-1), scalarIdentityEndpoint 1⟩

/-- The first independently given translation has the original identity state map. -/
def positiveChange := scalarTotalChange swapInterpretation (1 : ℤ)

/-- The second independently given translated change negates every original state. -/
def negativeChange := scalarTotalChange (Interpretation.identity booleanTheory) (-1 : ℤ)

/-- Keeping the identity theory translation but the wrong positive scalar
supplies an independent failure of the state equation. -/
def wrongNegativeChange := scalarTotalChange (Interpretation.identity booleanTheory) (1 : ℤ)

/-- Nonidentity theory comparison is established in the original quotient,
independently of the state square and of a choice of polynomial coordinates. -/
theorem theory_comparison_nonidentity : comparisons.source.theoryIso.hom ≠ 𝟙 polynomialBooleanTheory := by
  intro same
  exact theorySwap_nonidentity (congrArg (fun f : polynomialBooleanTheory ⟶ polynomialBooleanTheory => f.hom) same)

/-- The raw mixed theory equation relates the original swap and identity translations. -/
theorem theory_square : comparisons.TheorySquare positiveChange negativeChange := rfl

/-- The original all-algebra scalar point equation is stated using the
original endpoint and change projections. These opaque typed heads keep
concrete state-map reconstruction out of the whole total-square proof. -/
private theorem mixed_original_point_square
    (K : Type) [CommRing K] [Algebra ℤ K] (s : Bool) (x : Fin 1 → K) :
    (((polynomialTotalSemantics ℤ).map positiveChange.base.op.toLoc).toFunctor.map
      negativeChange.fiber).val.app K s (comparisons.source.stateIso.hom.val.app K s x) =
    (((polynomialTotalSemantics ℤ).map positiveChange.base.op.toLoc).toFunctor.map
      comparisons.target.stateIso.hom).val.app K s (positiveChange.fiber.val.app K s x) := by
  have left := swapPullback_apply (R := ℤ)
    (A := (⟨fun _ => 1, booleanNaturalModel ℤ⟩ : NaturalModels ℤ booleanTheory))
    (B := ((polynomialTotalSemantics ℤ).map (𝟙 polynomialBooleanTheory).op.toLoc).toFunctor.obj
      ⟨fun _ => 1, booleanNaturalModel ℤ⟩)
    negativeChange.fiber
    K s (comparisons.source.stateIso.hom.val.app K s x)
  have right := swapPullback_apply (R := ℤ)
    (A := (⟨fun _ => 1, booleanNaturalModel ℤ⟩ : NaturalModels ℤ booleanTheory))
    (B := ((polynomialTotalSemantics ℤ).map (𝟙 polynomialBooleanTheory).op.toLoc).toFunctor.obj
      ⟨fun _ => 1, booleanNaturalModel ℤ⟩)
    comparisons.target.stateIso.hom K s
    (positiveChange.fiber.val.app K s x)
  have endpoint := scalarIdentityEndpoint_hom_apply (1 : ℤˣ) K (Bool.not s)
    (positiveChange.fiber.val.app K s x)
  have scalar :
      negativeChange.fiber.val.app K (Bool.not s)
          (comparisons.source.stateIso.hom.val.app K s x) =
      (scalarFamily (Interpretation.identity booleanTheory) (1 : ℤ)).app K (Bool.not s)
        (positiveChange.fiber.val.app K s x) := by
    funext j
    change algebraMap ℤ K (-1) * (algebraMap ℤ K (-1) * x j) =
      algebraMap ℤ K 1 * (algebraMap ℤ K 1 * x j)
    simp only [map_neg, map_one, neg_mul, one_mul, neg_neg]
  exact left.trans (scalar.trans (endpoint.symm.trans right.symm))

/-- The original all-algebra native scalar equation produces the mixed total
square by the opaque generic constructor. The original endpoints and arrows
are passed by their own projections, with the same original common κ. -/
private theorem native_total_square :
    comparisons.source.toHom ≫ negativeChange = positiveChange ≫ comparisons.target.toHom :=
  polynomialRow_wholeHomSquare comparisons.source.toHom positiveChange
    comparisons.target.toHom negativeChange rfl rfl
    (fun K _ _ s x => heq_of_eq (mixed_original_point_square K s x))

/-- The actual E22 state equation, with both κ maps and the literal theory
transport, follows for the independently supplied polynomial changes. -/
theorem state_square : comparisons.StateSquare positiveChange negativeChange theory_square := by
  obtain ⟨q, square⟩ := (comparisons.square_iff positiveChange negativeChange).2 native_total_square
  exact square

/-- The mixed original component equations are consumed by E22's full arrow
comparison equivalence; no alternate change category or semantic image is used. -/
def mixedArrowComparison : Arrow.mk positiveChange ≅ Arrow.mk negativeChange :=
  polynomialArrowComparison comparisons positiveChange negativeChange theory_square
    ((polynomialStateSquare_iff_forall comparisons positiveChange negativeChange theory_square).1 state_square)

/-- The original prescribed rank equality is independent of module isomorphism,
and is retained when extracting the full source GL from its mixed theory endpoint. -/
def mixedSourceMatrices : PolynomialBasisFamily ℤ (fun _ : Bool => 1) :=
  polynomialEndpointMatrices comparisons.source rfl

/-- The two independent natural changes really differ on an original integer
state. This rules out replacing the negative translated map by the positive one. -/
private theorem changes_distinct : wrongNegativeChange ≠ negativeChange := by
  intro same
  have state := Pseudofunctor.CoGrothendieck.Hom.congr same
  simp only [eqToHom_refl, Category.comp_id] at state
  have value := congrArg
    (fun f : (⟨fun _ => 1, booleanNaturalModel ℤ⟩ : NaturalModels ℤ booleanTheory) ⟶
      ((polynomialTotalSemantics ℤ).map (𝟙 polynomialBooleanTheory).op.toLoc).toFunctor.obj
        ⟨fun _ => 1, booleanNaturalModel ℤ⟩ => f.val.app ℤ false (fun _ => 1) (0 : Fin 1)) state
  change algebraMap ℤ ℤ 1 * 1 = algebraMap ℤ ℤ (-1) * 1 at value
  norm_num at value

/-- Two original squares with the same invertible source endpoint determine
one target change. Total-arrow conversion and iso cancellation are checked
with arbitrary family, objects and arrows before any concrete model is supplied. -/
private theorem totalComparison_rightEdge_eq {J : Type u} [Category J]
    (F : TheorySemantics J) {X₀ X₁ Y₀ Y₁ : TotalCategory F}
    (d : TotalComparisonData F X₀ X₁ Y₀ Y₁) (h : X₀ ⟶ X₁) (k l : Y₀ ⟶ Y₁)
    (left : d.Square h k) (right : d.Square h l) : k = l :=
  (cancel_epi d.source.toIso.hom).1
    (((d.square_iff h k).1 left).trans (((d.square_iff h l).1 right).symm))

/-- The same original endpoint data reject the wrong translated state map;
the independent state equation is essential when the theory equation holds. -/
theorem no_wrong_state_square : ¬ comparisons.Square positiveChange wrongNegativeChange := by
  intro square
  apply changes_distinct
  exact totalComparison_rightEdge_eq (polynomialTotalSemantics ℤ) comparisons positiveChange
    wrongNegativeChange negativeChange square ⟨theory_square, state_square⟩

/-- The independent mixed fixture supplies all original E22 component data,
including the nonidentity source sort swap and the distinct target theory. -/
def originalMixedComparison :
    TotalComparison (polynomialTotalSemantics ℤ) positiveChange negativeChange :=
  ⟨comparisons, theory_square, state_square⟩

/-- The original nonflat reduction is an actual coefficient arrow used by
the whole polynomial family, rather than a pointwise matrix replacement. -/
def mixedReduction : CommRingCat.of ℤ ⟶ CommRingCat.of (ZMod 2) :=
  CommRingCat.ofHom NaturalInterpretationDegreeExamples.reductionRingHom

/-- The same nonidentity mixed comparison survives a nonflat coefficient
change through the actual CoGrothendieck functor. Its original α and β states
are coefficient-changed and followed by the owning nonidentity-theory χ. -/
def reducedMixedComparison := polynomialComparison_baseChange mixedReduction originalMixedComparison

/-- Actual coefficient transport preserves the original mixed whole square.
Both sides use total composition, so the equality consumes the original κ/χ
compatibility through the owning functor's map_comp law. -/
theorem reduced_mixed_square :
    (polynomialTotalCoefficientFunctor mixedReduction).map comparisons.source.toHom ≫
      (polynomialTotalCoefficientFunctor mixedReduction).map negativeChange =
    (polynomialTotalCoefficientFunctor mixedReduction).map positiveChange ≫
      (polynomialTotalCoefficientFunctor mixedReduction).map comparisons.target.toHom := by
  rw [← Functor.map_comp, ← Functor.map_comp, native_total_square]

end SHIGURE.ConstrainedChanges.PolynomialMixedTerminalExamples


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {P : PrimitivePresentation.{u}} [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {R : Type u} [CommRing R] {rank : P.signature.SortType → ℕ}
  {A B : NaturalModel R P.theory rank}

/-- Each original native isomorphism restricts along the actual selected
primitive names. The original all-algebra structure maps supply preservation,
so no identity-interpretation proof tree or new preservation premise is needed. -/
def ambientSelectedIso (U : DeclarationContext P) (a : NaturalLinearModelIso A B) :
    NaturalLinearModelIso (ambientModelSelect A U) (ambientModelSelect B U) where
  hom s := a.hom s.val
  inv s := a.inv s.val
  hom_inv_id := by
    apply NaturalLinearStateFamily.ext
    intro K inst alg s x
    exact a.toNaturalLinearStateIso.inv_hom_apply K s.val x
  inv_hom_id := by
    apply NaturalLinearStateFamily.ext
    intro K inst alg s x
    exact a.toNaturalLinearStateIso.hom_inv_apply K s.val x
  total_comm K _ _ f xs := by
    let native : (ambientModelSelect A U).evaluate K ⟶ (ambientModelSelect B U).evaluate K :=
      eqToHom (ambientModelSelect_evaluate_native A U K) ≫
        ObjectProperty.homMk ((Selected.names U).restrictStructureMap (a.structureMap K)) ≫
          eqToHom (ambientModelSelect_evaluate_native B U K).symm
    have points : native.hom.onSort = (fun s : Selected.SortName U => a.hom.app K s.val) := by
      funext s x
      simp only [native, Model.comp_apply, Model.eqToHom_apply, cast_eq]
      change ((Selected.names U).restrictStructureMap (a.structureMap K)).onSort s x = _
      exact SignatureNames.restrictStructureMap_apply (Selected.names U) (a.structureMap K) s x
    have original := native.hom.total_comm f xs
    rw [points] at original
    exact original
  quantity_comm K _ _ q xs := by
    let native : (ambientModelSelect A U).evaluate K ⟶ (ambientModelSelect B U).evaluate K :=
      eqToHom (ambientModelSelect_evaluate_native A U K) ≫
        ObjectProperty.homMk ((Selected.names U).restrictStructureMap (a.structureMap K)) ≫
          eqToHom (ambientModelSelect_evaluate_native B U K).symm
    have points : native.hom.onSort = (fun s : Selected.SortName U => a.hom.app K s.val) := by
      funext s x
      simp only [native, Model.comp_apply, Model.eqToHom_apply, cast_eq]
      change ((Selected.names U).restrictStructureMap (a.structureMap K)).onSort s x = _
      exact SignatureNames.restrictStructureMap_apply (Selected.names U) (a.structureMap K) s x
    have original := native.hom.quantity_comm q xs
    rw [points] at original
    exact original

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k} {D E : SemanticDiagram P R}

/-- Canonical original Law-name tagging keeps the one independently supplied
vertex isomorphism, including both original inverse families. -/
def diagramAmbientIso (a : WholeDiagramComparison D E) (v : P.shape.Vertex) :
    NaturalLinearModelIso (diagramAmbientModel D v) (diagramAmbientModel E v) where
  toNaturalLinearStateIso := (a.vertexIso v).toNaturalLinearStateIso
  total_comm := (a.vertexIso v).total_comm
  quantity_comm := (a.vertexIso v).quantity_comm

/-- The actual equation model changes only Law typing, so the selected
original native isomorphism retains all primitive and inverse equations. -/
def diagramContextIso
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (a : WholeDiagramComparison D E) (v : P.shape.Vertex) :
    NaturalLinearModelIso (selectedEquationModel (U v) (diagramContextModel D U v))
      (selectedEquationModel (U v) (diagramContextModel E U v)) where
  toNaturalLinearStateIso := (ambientSelectedIso (U v) (diagramAmbientIso a v)).toNaturalLinearStateIso
  total_comm := (ambientSelectedIso (U v) (diagramAmbientIso a v)).total_comm
  quantity_comm := (ambientSelectedIso (U v) (diagramAmbientIso a v)).quantity_comm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctx" => diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Every original whole native comparison restricts simultaneously. One
selected original vertex isomorphism is reused on every incident edge, both
shared endpoints, every fixed block and every retained parameter. -/
def diagramContextComparison {D E : SemanticDiagram P R} (a : WholeDiagramComparison D E) :
    WholeDiagramComparison (ctx D) (ctx E) where
  vertexIso v := diagramContextIso U a v
  shared_source e s hs K _ _ x := a.shared_source e s.val hs K x
  shared_target e s hs K _ _ x := a.shared_target e s.val hs K x
  fixed f K _ _ s x := a.fixed f K s x
  square e K _ _ s x := a.square e K s.val x
  parameter p K _ _ := a.parameter p.val K

/-- The actual context action is a functor on the original full groupoid
of native whole diagrams, retaining all simultaneous comparison arrows. -/
def diagramContextFunctor : SemanticDiagram P R ⥤ SemanticDiagram Qctx R where
  obj := ctx
  map := diagramContextComparison P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  map_id D := by
    apply WholeDiagramComparison.ext
    funext v
    apply NaturalLinearModelIso.ext <;> rfl
  map_comp a b := by
    apply WholeDiagramComparison.ext
    funext v
    apply NaturalLinearModelIso.ext <;> rfl

/-- The established candidate extraction/evaluation equivalence supplies
context transport on all original coefficient candidates and full GL arrows. -/
def candidateDiagramContextFunctor : CandidateDiagram P R ⥤ CandidateDiagram Qctx R :=
  candidateDiagramEvaluation ⋙
    diagramContextFunctor P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport ⋙
      semanticDiagramExtraction

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialExpressionRules PolynomialTermRuleTransport

variable {k R : Type u} [CommRing k] [CommRing R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))

/-- Retention of an original primitive output slot is exactly retention of
its authored total or quantity declaration, independently of its coefficients. -/
def ambientSlotKept (v : P.shape.Vertex) : PrimitiveOutputSlot (P.signature v) (P.rank v) → Prop
  | .inl ⟨f, _⟩ => Declaration.total f ∈ (U v).declarations
  | .inr ⟨q, _⟩ => Declaration.quantity q ∈ (U v).declarations

/-- Select the same primitive output coordinate with its original retained
name and exact output index. No output coefficient is truncated. -/
def ambientSlotSelect (v : P.shape.Vertex) :
    (s : PrimitiveOutputSlot (P.signature v) (P.rank v)) → ambientSlotKept P U v s →
      PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val)
  | .inl ⟨f, j⟩, h => .inl ⟨⟨f, h⟩, j⟩
  | .inr ⟨q, j⟩, h => .inr ⟨⟨q, h⟩, j⟩

/-- The retained slot's input variables are the original ordered input
coordinates under the existing named-reduct coordinate equivalence. -/
def ambientSlotVariables (v : P.shape.Vertex)
    (s : PrimitiveOutputSlot (P.signature v) (P.rank v)) (h : ambientSlotKept P U v s) :
    (ambientSlotSelect P U v s h).variables (Selected.signature (U v)) (P.rank v ∘ Subtype.val) ≃
      s.variables (P.signature v) (P.rank v) := by
  cases s with
  | inl f => exact totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f.1, h⟩
  | inr q => exact quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨q.1, h⟩

/-- Forget retention witnesses at the target assembly slot, preserving its
primitive tag and full original output index. -/
def ambientSlotLift (v : P.shape.Vertex) :
    PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val) →
      PrimitiveOutputSlot (P.signature v) (P.rank v)
  | .inl ⟨f, j⟩ => .inl ⟨f.val, j⟩
  | .inr ⟨q, j⟩ => .inr ⟨q.val, j⟩

/-- Every target assembly slot has its original retained declaration. -/
theorem ambientSlotLift_kept (v : P.shape.Vertex)
    (s : PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val)) :
    ambientSlotKept P U v (ambientSlotLift P U v s) := by
  cases s with
  | inl f => exact f.1.property
  | inr q => exact q.1.property

/-- Selecting that original slot recovers the precise target assembly slot. -/
theorem ambientSlotSelect_lift (v : P.shape.Vertex)
    (s : PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val)) :
    ambientSlotSelect P U v (ambientSlotLift P U v s) (ambientSlotLift_kept P U v s) = s := by
  cases s <;> rfl

/-- The raw context action on a vertex is the established native name
restriction followed by coefficient extraction, before degree or Law tests. -/
def ambientRecordValue (v : P.shape.Vertex)
    (C : CoefficientStructure R (P.signature v) (P.rank v)) :
    CoefficientStructure R (Selected.signature (U v)) (P.rank v ∘ Subtype.val) :=
  (C.toNatural.restrict (Selected.names (U v))).coefficients

/-- Each actual retained output polynomial is the full source polynomial
renamed by its original typed input equivalence. -/
theorem ambientRecordValue_slot (v : P.shape.Vertex)
    (C : CoefficientStructure R (P.signature v) (P.rank v))
    (s : PrimitiveOutputSlot (P.signature v) (P.rank v)) (h : ambientSlotKept P U v s) :
    coefficientStructureSlotEquiv R (ambientRecordValue P U v C) (ambientSlotSelect P U v s h) =
      MvPolynomial.rename (ambientSlotVariables P U v s h).symm
        (coefficientStructureSlotEquiv R C s) := by
  cases s with
  | inl f =>
    change (C.toNatural.restrict (Selected.names (U v))).coefficients.total ⟨f.1,h⟩ f.2 = _
    rw [NaturalStructure.coefficients_restrict_total, CoefficientStructure.coefficients_toNatural]
    rfl
  | inr q =>
    change (C.toNatural.restrict (Selected.names (U v))).coefficients.quantity ⟨q.1,h⟩ q.2 = _
    rw [NaturalStructure.coefficients_restrict_quantity, CoefficientStructure.coefficients_toNatural]
    rfl

/-- The original full degree test implies the actual target assembly's
full degree test; intermediate arithmetic remains unbounded. -/
theorem ambientRecordValue_bounded (v : P.shape.Vertex)
    (C : CoefficientStructure R (P.signature v) (P.rank v))
    (bounded : C.HasDegreeBounds (P.degree v)) :
    (ambientRecordValue P U v C).HasDegreeBounds ((P.degree v).restrict (Selected.names (U v))) := by
  have original : C.toNatural.HasDegreeBounds (P.degree v) := by
    change C.toNatural.coefficients.HasDegreeBounds (P.degree v)
    rw [CoefficientStructure.coefficients_toNatural]
    exact bounded
  exact original.restrict (Selected.names (U v))

/-- The original source assembly's Law tests construct the selected native
model using canonical Law naming and the proved native name-reduct semantics.
No finished target model or residual certificate is a supplied premise. -/
theorem ambientRecordValue_laws (v : P.shape.Vertex)
    (C : CoefficientStructure R (P.signature v) (P.rank v))
    (laws : ∀ l j ν, coeff ν ((P.equation v l).residual C.toNatural j) = 0) :
    ∀ l j ν, coeff ν ((selectedEquation (U v) l).residual (ambientRecordValue P U v C).toNatural j) = 0 := by
  let original := naturalModelOfResidualCoefficients (P.equation v) C.toNatural laws
  let named : NaturalModel R (diagramPresentation P v).theory (P.rank v) :=
    ⟨original.val, fun K _ _ l => original.property K l.val⟩
  let selected := selectedEquationModel (U v) (ambientModelSelect named (U v))
  have recovered : (ambientRecordValue P U v C).toNatural = selected.val :=
    NaturalStructure.toNatural_coefficients selected.val
  rw [recovered]
  exact (equationTheory_holds_all_iff_coeff_zero (selectedEquation (U v)) selected.val).1 selected.property

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialExpressionRules PolynomialTermRuleTransport

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxCandidate" => diagramContextCandidate P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- The actual heterogeneous whole-rule type map retains vertex records,
retained primitive slots and the existing scalar type. Omitted primitive
slots map to that scalar type with value zero; they never become root inputs. -/
def diagramContextRuleType : DiagramRuleType P → DiagramRuleType Qctx := by
  classical
  intro t
  exact match t with
    | none => none
    | some (.inr _) => some (.inr PUnit.unit)
    | some (.inl ⟨v, none⟩) => some (.inl ⟨v, none⟩)
    | some (.inl ⟨v, some s⟩) =>
      if h : ambientSlotKept P U v s then some (.inl ⟨v, some (ambientSlotSelect P U v s h)⟩)
      else some (.inr PUnit.unit)

/-- The whole-rule value action uses the already constructed context
candidate at the root, native coefficient restriction at vertex records,
full typed renaming at retained slots and identity on original scalar entries. -/
def diagramContextRuleData : (t : DiagramRuleType P) →
    diagramRuleData P R t → diagramRuleData Qctx R
      (diagramContextRuleType P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport t) := by
  classical
  intro t x
  rcases t with _ | (⟨v, _ | s⟩ | scalar)
  · exact ctxCandidate x.toSemantic
  · exact ambientRecordValue P U v x
  · by_cases h : ambientSlotKept P U v s
    · simp only [diagramContextRuleType, dif_pos h]
      exact MvPolynomial.rename (ambientSlotVariables P U v s h).symm x
    · simp only [diagramContextRuleType, dif_neg h]
      exact (0 : R)
  · exact x

/-- All target primitive assembly positions select their exact original
source placeholder; the two finite arities may be different. -/
def ambientAssemblyInput (v : P.shape.Vertex)
    (j : Fin (Nat.card (PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val)))) :
    Fin (Nat.card (PrimitiveOutputSlot (P.signature v) (P.rank v))) :=
  primitiveOutputSlotEnumeration (ambientSlotLift P U v
    ((primitiveOutputSlotEnumeration (sig := Selected.signature (U v))
      (rank := P.rank v ∘ Subtype.val)).symm j))

/-- Original whole-root scalar slots retain each actual rectangular matrix
entry, each retained parameter and each same original inverse-unit position. -/
def ambientWholeAssemblyInput : DiagramAssemblySlot Qctx → DiagramAssemblySlot P
  | .inl v => .inl v
  | .inr (.inl ⟨e,s,i,j⟩) => .inr (.inl ⟨e,s.val,i,j⟩)
  | .inr (.inr (.inl ⟨p,j⟩)) => .inr (.inr (.inl ⟨p.val,j⟩))
  | .inr (.inr (.inr i)) => .inr (.inr (.inr i))

/-- At every retained whole-root placeholder the selected source type is
the exact original target input type, including all scalar tags. -/
theorem ambientWholeAssemblyInput_type (s : DiagramAssemblySlot Qctx) :
    diagramContextRuleType P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
      (diagramAssemblyType P (ambientWholeAssemblyInput P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport s)) = diagramAssemblyType Qctx s := by
  cases s with
  | inl v => rfl
  | inr scalar => rcases scalar with ⟨e,s,i,j⟩ | (⟨p,j⟩ | i) <;> rfl

/-- Retype an actual source placeholder along its proved target type. The
open expression still reads that source position and introduces no constants. -/
private def openVariableAt {S : RuleShape.{u}} {D : RuleData.{u,u} S}
    {ι : Type wCtx} {Γ : ι → S.TypeName} (j : ι) {t : S.TypeName} (same : Γ j = t) :
    OpenRuleExpr D Γ t := same ▸ OpenRuleExpr.var j

/-- The retyped placeholder reads exactly its transported original value. -/
private theorem openVariableAt_evaluates {S : RuleShape.{u}} {D : RuleData.{u,u} S}
    {ι : Type wCtx} {Γ : ι → S.TypeName} (values : (j : ι) → D.Data (Γ j))
    (j : ι) {t : S.TypeName} (same : Γ j = t) :
    OpenRuleEvaluates values (openVariableAt j same) (cast (congrArg D.Data same) (values j)) := by
  cases same
  exact OpenRuleEvaluates.var j

/-- An actual open target whole-assembly tree obtains each input by its
original source placeholder. Different retained slot counts and scalar arities
are handled by the original finite enumerations and the proved type equality. -/
def diagramContextRootTree :
    OpenRuleExpr (wholeDiagramRules Qctx R)
      (fun j : Fin ((diagramRuleShape P).arity DiagramRule.assemble) =>
        diagramContextRuleType P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
          ((diagramRuleShape P).inputType DiagramRule.assemble j)) none :=
  OpenRuleExpr.app (R := wholeDiagramRules Qctx R) DiagramRule.assemble PUnit.unit (fun j =>
    let s := (diagramAssemblyEnumeration Qctx).symm j
    openVariableAt (D := wholeDiagramRules Qctx R)
      (Γ := fun i : Fin ((diagramRuleShape P).arity DiagramRule.assemble) =>
        diagramContextRuleType P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
          ((diagramRuleShape P).inputType DiagramRule.assemble i))
      (diagramAssemblyEnumeration P
        (ambientWholeAssemblyInput P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s))
      (by
        simpa only [diagramRuleShape, Equiv.symm_apply_apply] using
          (ambientWholeAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities
            extraSupport unitSupport s)))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxCandidate" => diagramContextCandidate P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxSemantic" => diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- The actual target root tuple reads the whole original source tuple.
This raw operation uses no root-domain proof, model or finished candidate. -/
def diagramContextRootInputs
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s)) :
    (s : DiagramAssemblySlot Qctx) → diagramRuleData Qctx R (diagramAssemblyType Qctx s)
  | .inl v => ambientRecordValue P U v (x (.inl v))
  | .inr (.inl ⟨e,s,i,j⟩) => x (.inr (.inl ⟨e,s.val,i,j⟩))
  | .inr (.inr (.inl ⟨p,j⟩)) => x (.inr (.inr (.inl ⟨p.val,j⟩)))
  | .inr (.inr (.inr i)) => x (.inr (.inr (.inr i)))

/-- Two supplied inverses of the same actual scalar coincide over any
commutative ring, including a zero ring. No rank or nontriviality is inferred. -/
private theorem inverseScalar_unique {A : Type u} [CommRing A] {a b g : A}
    (ha : a * g = 1) (hb : b * g = 1) : a = b := by
  calc
    a = a * (g * b) := by rw [mul_comm g b, hb, mul_one]
    _ = (a * g) * b := (mul_assoc a g b).symm
    _ = b := by rw [ha, one_mul]

/-- Each original inverse-unit root position is the selected candidate's
inverse of that same retained scalar. Uniqueness is used only after the full
unit polynomial readback, never after an arbitrary basis change. -/
theorem diagramContextCandidate_unitInverse (c : CandidateDiagram P R) (i : P.UnitName) :
    c.unitInverse i = (ctxCandidate c.toSemantic).unitInverse i := by
  apply inverseScalar_unique (g := aeval c.data.coordinates (P.unitValue i)) (c.unitEquation i)
  have target := (ctxCandidate c.toSemantic).unitEquation i
  have coordinates := diagramContextNaturalData_coordinates P U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport c.toSemantic
  have value : aeval (ctxSemantic c.toSemantic).toNaturalDiagramData.coordinates
      (selectedDiagramPolynomial P U trees closed (P.unitValue i) (unitSupport i)) =
      aeval c.data.coordinates (P.unitValue i) :=
    (congrArg (fun coords : selectedDiagramCoordinate P U trees closed → R =>
      aeval coords (selectedDiagramPolynomial P U trees closed (P.unitValue i) (unitSupport i))) coordinates).trans
        ((selectedDiagramPolynomial_aeval P U trees closed c.toSemantic (P.unitValue i) (unitSupport i)).trans
          (congrArg (fun coords : P.Coordinate → R => aeval coords (P.unitValue i)) c.toNaturalData_coordinates))
  exact (congrArg (fun z : R => (ctxCandidate c.toSemantic).unitInverse i * z) value).symm.trans target

/-- The target root values coincide with actual quote inputs of the context
candidate derived from the source root domain. Vertex recovery uses the
original full bound test; scalars retain their original positions and inverses. -/
theorem diagramContextRootInputs_quote
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s))
    (defined : DiagramAssemblyDefined P x) :
    diagramContextRootInputs P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x =
      diagramQuoteInputs Qctx (ctxCandidate (diagramAssemblyCandidate P x defined).toSemantic) := by
  funext s
  cases s with
  | inl v =>
    change ambientRecordValue P U v (x (.inl v)) =
      ((ctxSemantic (diagramAssemblyCandidate P x defined).toSemantic).toNaturalDiagramData.readout.vertex v).coefficients
    have readback := congrArg NaturalStructure.coefficients
      ((ctxSemantic (diagramAssemblyCandidate P x defined).toSemantic).toNaturalDiagramData.readout_recovers_vertex v)
    have vertex := congrArg (fun A : NaturalStructure R (P.signature v) (P.rank v) =>
      (A.restrict (Selected.names (U v))).coefficients)
        (diagramAssembly_recovers_full_vertex P x defined v)
    exact vertex.symm.trans readback.symm
  | inr scalar =>
    rcases scalar with ⟨e,s,i,j⟩ | (⟨p,j⟩ | i)
    · change x (.inr (.inl ⟨e,s.val,i,j⟩)) =
        ((diagramContextChange P U trees closed (diagramAssemblyCandidate P x defined).toSemantic e).val.matrices s) i j
      change x (.inr (.inl ⟨e,s.val,i,j⟩)) =
        ((diagramAssemblyCandidate P x defined).data.matrices e).toNatural.matrices s.val i j
      exact (congrArg (fun H => H s.val i j)
        (StateMatrices.matrices_toNatural ((diagramAssemblyCandidate P x defined).data.matrices e))).symm
    · rfl
    · exact diagramContextCandidate_unitInverse P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport (diagramAssemblyCandidate P x defined) i

/-- The actual source whole-root domain therefore entails every target
whole-root condition, including all paths, fixed data, extra equations and
unit inverse equations, at the raw selected placeholder tuple. -/
theorem diagramContextRootInputs_defined
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s))
    (defined : DiagramAssemblyDefined P x) :
    DiagramAssemblyDefined Qctx
      (diagramContextRootInputs P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x) := by
  rw [diagramContextRootInputs_quote P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x defined]
  exact diagramQuoteInputs_defined Qctx (ctxCandidate (diagramAssemblyCandidate P x defined).toSemantic)

/-- Actual target root assembly at the original source placeholders recovers
the same constructed context candidate, including its inverse-unit entries. -/
theorem diagramContextRootInputs_candidate
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s))
    (defined : DiagramAssemblyDefined P x) :
    diagramAssemblyCandidate Qctx
      (diagramContextRootInputs P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x)
      (diagramContextRootInputs_defined P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x defined) =
      ctxCandidate (diagramAssemblyCandidate P x defined).toSemantic := by
  apply CandidateDiagram.eq_of_data_inverse_eq
  · exact (congrArg (diagramAssemblyRaw (R := R) Qctx)
      (diagramContextRootInputs_quote P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x defined)).trans
        (diagramAssemblyRaw_quoteInputs (R := R) Qctx
          (ctxCandidate (diagramAssemblyCandidate P x defined).toSemantic))
  · exact (congrArg (diagramAssemblyInverse (R := R) Qctx)
      (diagramContextRootInputs_quote P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x defined)).trans
        (diagramAssemblyInverse_quoteInputs (R := R) Qctx
          (ctxCandidate (diagramAssemblyCandidate P x defined).toSemantic))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialExpressionRules PolynomialTermRuleTransport

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "onTypeCtx" => diagramContextRuleType P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "onDataCtx" => diagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "rootValues" => diagramContextRootInputs (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Each retained slot's existing arithmetic substitution uses the actual
coordinate-renaming polynomial and the two already proved grammar embeddings. -/
def ambientArithmeticSubstitution (v : P.shape.Vertex)
    (s : PrimitiveOutputSlot (P.signature v) (P.rank v)) (h : ambientSlotKept P U v s) :
    RuleExpressionSubstitution (arithmeticRules R (s.variables (P.signature v) (P.rank v)))
      (wholeDiagramRules Qctx R) :=
  ((diagramVertexSubstitution (R := R) Qctx v).comp
    (primitiveSlotSubstitution (R := R) ((P.degree v).restrict (Selected.names (U v)))
      (selectedEquation (U v)) (ambientSlotSelect P U v s h))).comp
        (polynomialSubstitution (R := R) (fun i => X ((ambientSlotVariables P U v s h).symm i)))

/-- The arithmetic replacement reads every full original polynomial by
its typed input rename, using existing primitive C/X/add/mul soundness. -/
theorem ambientArithmeticSubstitution_sound (v : P.shape.Vertex)
    (s : PrimitiveOutputSlot (P.signature v) (P.rank v)) (h : ambientSlotKept P U v s) :
    RuleExpressionSubstitutionSound
      (ambientArithmeticSubstitution (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v s h)
      (fun _ p => MvPolynomial.rename (ambientSlotVariables P U v s h).symm p) := by
  have renameVariables : MvPolynomial.aeval (R := R) (fun i =>
        (X ((ambientSlotVariables P U v s h).symm i) :
          MvPolynomial ((ambientSlotSelect P U v s h).variables
            (Selected.signature (U v)) (P.rank v ∘ Subtype.val)) R)) =
      MvPolynomial.rename (ambientSlotVariables P U v s h).symm := by
    ext i
    rw [MvPolynomial.aeval_X, MvPolynomial.rename_X]
  have embedded := RuleExpressionSubstitution.comp_sound (diagramVertexSubstitution (R := R) Qctx v)
    (primitiveSlotSubstitution (R := R) ((P.degree v).restrict (Selected.names (U v)))
      (selectedEquation (U v)) (ambientSlotSelect P U v s h))
    (fun _ p => p) (fun _ p => p)
    (primitiveSlotSubstitution_sound (R := R) _ _ _) (diagramVertexSubstitution_sound (R := R) Qctx v)
  have result := RuleExpressionSubstitution.comp_sound
    ((diagramVertexSubstitution (R := R) Qctx v).comp
      (primitiveSlotSubstitution (R := R) ((P.degree v).restrict (Selected.names (U v)))
        (selectedEquation (U v)) (ambientSlotSelect P U v s h)))
    (polynomialSubstitution (R := R) (fun i => X ((ambientSlotVariables P U v s h).symm i)))
    (fun _ p => MvPolynomial.aeval (R := R) (fun i =>
        (X ((ambientSlotVariables P U v s h).symm i) :
          MvPolynomial ((ambientSlotSelect P U v s h).variables
            (Selected.signature (U v)) (P.rank v ∘ Subtype.val)) R)) p)
    (fun _ p => p) (polynomialSubstitution_sound (R := R) _) embedded
  rw [renameVariables] at result
  exact result

/-- The finite target vertex-assembly input is typed by its precise retained
original source placeholder. Target and source primitive counts are distinct. -/
theorem ambientAssemblyInput_type (v : P.shape.Vertex)
    (j : Fin (Nat.card (PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val)))) :
    onTypeCtx ((diagramRuleShape P).inputType (.vertex v .assemble) (ambientAssemblyInput P U v j)) =
      (diagramRuleShape Qctx).inputType (.vertex v .assemble) j := by
  classical
  simp only [diagramRuleShape, primitiveRecordShape, ambientAssemblyInput,
    Equiv.symm_apply_apply]
  rw [diagramContextRuleType, dif_pos (ambientSlotLift_kept P U v _), ambientSlotSelect_lift]
  rfl

/-- Actual heterogeneous target vertex assembly selects only retained
original polynomial placeholders. No record or model is a rule parameter. -/
def diagramContextVertexTree (v : P.shape.Vertex) :
    OpenRuleExpr (wholeDiagramRules Qctx R)
      (fun j : Fin ((diagramRuleShape P).arity (.vertex v .assemble)) =>
        onTypeCtx ((diagramRuleShape P).inputType (.vertex v .assemble) j))
      (onTypeCtx ((diagramRuleShape P).resultType (.vertex v .assemble))) :=
  OpenRuleExpr.app (R := wholeDiagramRules Qctx R) (DiagramRule.vertex v .assemble) PUnit.unit (fun j =>
    openVariableAt (D := wholeDiagramRules Qctx R)
      (Γ := fun i : Fin ((diagramRuleShape P).arity (.vertex v .assemble)) =>
        onTypeCtx ((diagramRuleShape P).inputType (.vertex v .assemble) i))
      (ambientAssemblyInput P U v j)
      (ambientAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v j))

/-- The full original finite grammar is translated by actual target open
trees: retained arithmetic, differently sized vertex and whole assemblies,
original scalar constants, and zero-valued discarded arithmetic slots. -/
def diagramContextSubstitution :
    RuleExpressionSubstitution (wholeDiagramRules P R) (wholeDiagramRules Qctx R) where
  onType := onTypeCtx
  rule
    | .vertex v (.arithmetic s a), p => by
      classical
      by_cases h : ambientSlotKept P U v s
      · simpa only [diagramRuleShape, primitiveRecordShape, diagramContextRuleType, dif_pos h] using
          (ambientArithmeticSubstitution (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v s h).rule a p
      · simp only [diagramRuleShape, primitiveRecordShape, diagramContextRuleType, dif_neg h]
        exact OpenRuleExpr.app (R := wholeDiagramRules Qctx R) DiagramRule.scalar (0 : R) (fun j => Fin.elim0 j)
    | .vertex v .assemble, _ =>
      diagramContextVertexTree P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v
    | .scalar, p => OpenRuleExpr.app (R := wholeDiagramRules Qctx R) DiagramRule.scalar p (fun j => Fin.elim0 j)
    | .assemble, _ =>
      diagramContextRootTree P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialExpressionRules PolynomialTermRuleTransport

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "onTypeCtx" => diagramContextRuleType P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "onDataCtx" => diagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "rootValues" => diagramContextRootInputs (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "subCtx" => diagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Apply an enumeration's original inverse law to an entire dependent slot
action, including its result type and all proof-indexed internal arguments. -/
private theorem primitiveSlotAction_enum_heq
    {sig : Signature.{u}} {rank : sig.SortType → ℕ}
    [Finite sig.Total] [Finite sig.Quantity]
    {β : PrimitiveOutputSlot sig rank → Type u}
    (f : (s : PrimitiveOutputSlot sig rank) → β s)
    (s : PrimitiveOutputSlot sig rank) :
    HEq (f ((primitiveOutputSlotEnumeration (sig := sig) (rank := rank)).symm
      (primitiveOutputSlotEnumeration s))) (f s) :=
  congr_arg_heq f
    ((primitiveOutputSlotEnumeration (sig := sig) (rank := rank)).symm_apply_apply s)

/-- The enumerated coefficient input is heterogeneously the original full
slot polynomial. The whole dependent value is transported at once. -/
private theorem coefficientStructureInputEquiv_enum_heq
    {sig : Signature.{u}} {rank : sig.SortType → ℕ}
    [Finite sig.Total] [Finite sig.Quantity]
    {T : Type u} [CommRing T]
    (C : CoefficientStructure T sig rank) (s : PrimitiveOutputSlot sig rank) :
    HEq (coefficientStructureInputEquiv T C
      (primitiveOutputSlotEnumeration s))
      (coefficientStructureSlotEquiv T C s) := by
  change HEq
    (coefficientStructureSlotEquiv T C
      ((primitiveOutputSlotEnumeration (sig := sig) (rank := rank)).symm
        (primitiveOutputSlotEnumeration s)))
    (coefficientStructureSlotEquiv T C s)
  exact primitiveSlotAction_enum_heq (coefficientStructureSlotEquiv T C) s

/-- The target finite vertex tuple reads each retained original polynomial
from its exact source position. Both finite enumerations transport the whole
dependent data action, before its actual retained-polynomial readback. -/
private theorem ambientAssemblyInput_value (v : P.shape.Vertex)
    (C : CoefficientStructure R (P.signature v) (P.rank v))
    (j : Fin (Nat.card (PrimitiveOutputSlot (Selected.signature (U v)) (P.rank v ∘ Subtype.val)))) :
    cast (congrArg (diagramRuleData Qctx R)
      (ambientAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v j))
      (onDataCtx _ ((coefficientStructureInputEquiv R C) (ambientAssemblyInput P U v j))) =
      coefficientStructureInputEquiv R (ambientRecordValue P U v C) j := by
  classical
  apply eq_of_heq
  rw [cast_heq_iff_heq]
  obtain ⟨s, rfl⟩ := (primitiveOutputSlotEnumeration
    (sig := Selected.signature (U v)) (rank := P.rank v ∘ Subtype.val)).surjective j
  let sourceEnum := primitiveOutputSlotEnumeration
    (sig := P.signature v) (rank := P.rank v)
  let targetEnum := primitiveOutputSlotEnumeration
    (sig := Selected.signature (U v)) (rank := P.rank v ∘ Subtype.val)
  let action := fun t : PrimitiveOutputSlot (P.signature v) (P.rank v) =>
    onDataCtx (some (.inl ⟨v, some t⟩)) (coefficientStructureSlotEquiv R C t)
  change HEq
    (action (sourceEnum.symm (sourceEnum
      (ambientSlotLift P U v (targetEnum.symm (targetEnum s))))))
    (coefficientStructureInputEquiv R (ambientRecordValue P U v C) (targetEnum s))
  have sourceStep := primitiveSlotAction_enum_heq action
    (ambientSlotLift P U v (targetEnum.symm (targetEnum s)))
  have targetStep := primitiveSlotAction_enum_heq
    (fun t => action (ambientSlotLift P U v t)) s
  have native : HEq (action (ambientSlotLift P U v s))
      (coefficientStructureSlotEquiv R (ambientRecordValue P U v C) s) := by
    cases s with
    | inl f =>
      simpa only [action, ambientSlotLift, diagramContextRuleData,
        diagramContextRuleType, ambientSlotKept, dif_pos f.1.property,
        eq_mpr_eq_cast, cast_heq_iff_heq] using
        heq_of_eq (ambientRecordValue_slot P U v C
          (.inl ⟨f.1.val, f.2⟩) f.1.property).symm
    | inr q =>
      simpa only [action, ambientSlotLift, diagramContextRuleData,
        diagramContextRuleType, ambientSlotKept, dif_pos q.1.property,
        eq_mpr_eq_cast, cast_heq_iff_heq] using
        heq_of_eq (ambientRecordValue_slot P U v C
          (.inr ⟨q.1.val, q.2⟩) q.1.property).symm
  have targetValue := coefficientStructureInputEquiv_enum_heq
    (ambientRecordValue P U v C) s
  exact sourceStep.trans (targetStep.trans (native.trans targetValue.symm))

/-- Every actual target whole-root placeholder reads the raw selected
source input tuple, with all scalar and vertex types transported together. -/
private theorem ambientWholeAssemblyInput_value
    (x : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s))
    (s : DiagramAssemblySlot Qctx) :
    cast (congrArg (diagramRuleData Qctx R)
      (ambientWholeAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s))
      (onDataCtx _ (x (ambientWholeAssemblyInput P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport s))) = rootValues x s := by
  cases s with
  | inl v => rfl
  | inr scalar => rcases scalar with ⟨e,s,i,j⟩ | (⟨p,j⟩ | i) <;> rfl

/-- Actual heterogeneous vertex assembly evaluates the selected original
record. Its degree and Law domain are derived entirely from the original
source rule domain and the proved native selection semantics. -/
private theorem diagramContextVertexTree_sound (v : P.shape.Vertex)
    (p : (wholeDiagramRules P R).Parameter (.vertex v .assemble))
    (values : (j : Fin ((diagramRuleShape P).arity (.vertex v .assemble))) →
      diagramRuleData P R ((diagramRuleShape P).inputType (.vertex v .assemble) j))
    (defined : (p,values) ∈ (wholeDiagramRules P R).domain (.vertex v .assemble)) :
    OpenRuleEvaluates (R := wholeDiagramRules Qctx R)
      (fun j => onDataCtx ((diagramRuleShape P).inputType (.vertex v .assemble) j) (values j))
      (diagramContextVertexTree P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v)
      (onDataCtx (some (.inl ⟨v, none⟩))
        ((wholeDiagramRules P R).interpret (.vertex v .assemble) ⟨(p,values),defined⟩)) := by
  let C : CoefficientStructure R (P.signature v) (P.rank v) :=
    (coefficientStructureInputEquiv R).symm values
  have same : coefficientStructureInputEquiv R C = values :=
    (coefficientStructureInputEquiv R).apply_symm_apply values
  have source : C.HasDegreeBounds (P.degree v) ∧
      ∀ l j ν, coeff ν ((P.equation v l).residual C.toNatural j) = 0 := defined
  have domain : (PUnit.unit, coefficientStructureInputEquiv R (ambientRecordValue P U v C)) ∈
      (wholeDiagramRules Qctx R).domain (.vertex v .assemble) := by
    apply (primitiveRecordRules_assemble_domain
      (sig := Selected.signature (U v)) (rank := P.rank v ∘ Subtype.val)
      R ((P.degree v).restrict (Selected.names (U v))) (selectedEquation (U v))
      PUnit.unit (coefficientStructureInputEquiv R (ambientRecordValue P U v C))).2
    rw [Equiv.symm_apply_apply]
    exact ⟨ambientRecordValue_bounded P U v C source.1,
      ambientRecordValue_laws P U v C source.2⟩
  have evaluated := OpenRuleEvaluates.app (R := wholeDiagramRules Qctx R)
    (Γ := fun j : Fin ((diagramRuleShape P).arity (.vertex v .assemble)) =>
      onTypeCtx ((diagramRuleShape P).inputType (.vertex v .assemble) j))
    (inputs := fun j => onDataCtx ((diagramRuleShape P).inputType (.vertex v .assemble) j) (values j))
    (.vertex v .assemble) PUnit.unit
    (fun j => openVariableAt (D := wholeDiagramRules Qctx R) (ambientAssemblyInput P U v j)
      (ambientAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v j))
    (coefficientStructureInputEquiv R (ambientRecordValue P U v C))
    (fun j => by
      let index := ambientAssemblyInput P U v j
      have inputType := ambientAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v j
      have placeholder := openVariableAt_evaluates (D := wholeDiagramRules Qctx R)
        (Γ := fun i : Fin ((diagramRuleShape P).arity (.vertex v .assemble)) =>
          onTypeCtx ((diagramRuleShape P).inputType (.vertex v .assemble) i))
        (fun i => onDataCtx ((diagramRuleShape P).inputType (.vertex v .assemble) i) (values i)) index inputType
      have valuesAt : values index = (coefficientStructureInputEquiv R C) index :=
        (congrFun same index).symm
      have readback : cast (congrArg (diagramRuleData Qctx R) inputType)
          (onDataCtx ((diagramRuleShape P).inputType (.vertex v .assemble) index) (values index)) =
          coefficientStructureInputEquiv R (ambientRecordValue P U v C) j :=
        (congrArg (fun x : diagramRuleData P R ((diagramRuleShape P).inputType (.vertex v .assemble) index) =>
          cast (congrArg (diagramRuleData Qctx R) inputType)
            (onDataCtx ((diagramRuleShape P).inputType (.vertex v .assemble) index) x)) valuesAt).trans
              (ambientAssemblyInput_value P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v C j)
      exact readback ▸ placeholder) domain
  change OpenRuleEvaluates (R := wholeDiagramRules Qctx R) (i := some (.inl ⟨v, none⟩))
    _ _ (ambientRecordValue P U v C)
  have recovered := (coefficientStructureInputEquiv R).symm_apply_apply (ambientRecordValue P U v C)
  exact recovered ▸ evaluated

/-- The actual target root open tree evaluates the constructed whole context
candidate from the original source rule's full domain. Its root inputs retain
original positions, all final equations and their uniquely determined inverses. -/
private theorem diagramContextRootTree_sound
    (p : (wholeDiagramRules P R).Parameter .assemble)
    (values : (j : Fin ((diagramRuleShape P).arity .assemble)) →
      diagramRuleData P R ((diagramRuleShape P).inputType .assemble j))
    (defined : (p,values) ∈ (wholeDiagramRules P R).domain .assemble) :
    OpenRuleEvaluates (R := wholeDiagramRules Qctx R)
      (fun j => onDataCtx ((diagramRuleShape P).inputType .assemble j) (values j))
      (diagramContextRootTree P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
      (onDataCtx none ((wholeDiagramRules P R).interpret .assemble ⟨(p,values),defined⟩)) := by
  let x := (diagramAssemblyInputsEquiv P R).symm values
  have same : diagramAssemblyInputsEquiv P R x = values := (diagramAssemblyInputsEquiv P R).apply_symm_apply values
  have source : DiagramAssemblyDefined P x := defined
  have target := diagramContextRootInputs_defined P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x source
  have evaluated := OpenRuleEvaluates.app (R := wholeDiagramRules Qctx R)
    (Γ := fun j : Fin ((diagramRuleShape P).arity .assemble) =>
      onTypeCtx ((diagramRuleShape P).inputType .assemble j))
    (inputs := fun j => onDataCtx ((diagramRuleShape P).inputType .assemble j) (values j))
    .assemble PUnit.unit
    (fun j =>
      let s := (diagramAssemblyEnumeration Qctx).symm j
      openVariableAt (D := wholeDiagramRules Qctx R)
        (Γ := fun i : Fin ((diagramRuleShape P).arity .assemble) =>
          onTypeCtx ((diagramRuleShape P).inputType .assemble i))
        (diagramAssemblyEnumeration P
          (ambientWholeAssemblyInput P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s))
        (by
          simpa only [diagramRuleShape, Equiv.symm_apply_apply] using
            (ambientWholeAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s)))
    (diagramAssemblyInputsEquiv Qctx R (rootValues x))
    (fun j => by
      let s := (diagramAssemblyEnumeration Qctx).symm j
      let sourceSlot := ambientWholeAssemblyInput P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s
      let sourceIndex := diagramAssemblyEnumeration P sourceSlot
      have inputType : onTypeCtx ((diagramRuleShape P).inputType .assemble sourceIndex) =
          diagramAssemblyType Qctx s := by
        simpa only [sourceIndex, diagramRuleShape, Equiv.symm_apply_apply] using
          (ambientWholeAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s)
      have placeholder := openVariableAt_evaluates (D := wholeDiagramRules Qctx R)
        (Γ := fun j : Fin ((diagramRuleShape P).arity .assemble) =>
          onTypeCtx ((diagramRuleShape P).inputType .assemble j))
        (fun j => onDataCtx ((diagramRuleShape P).inputType .assemble j) (values j)) sourceIndex inputType
      let action := fun t : DiagramAssemblySlot P =>
        onDataCtx (diagramAssemblyType P t) (x t)
      have valuesAt : values sourceIndex = (diagramAssemblyInputsEquiv P R x) sourceIndex :=
        (congrFun same sourceIndex).symm
      have sourceRead : HEq
          (onDataCtx ((diagramRuleShape P).inputType .assemble sourceIndex) (values sourceIndex))
          (action sourceSlot) :=
        (heq_of_eq (congrArg (onDataCtx ((diagramRuleShape P).inputType .assemble sourceIndex)) valuesAt)).trans
          (congr_arg_heq action ((diagramAssemblyEnumeration P).symm_apply_apply sourceSlot))
      have value := ambientWholeAssemblyInput_value P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x s
      have directRead : HEq (action sourceSlot) (rootValues x s) :=
        (cast_heq (congrArg (diagramRuleData Qctx R)
          (ambientWholeAssemblyInput_type P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport s))
          (action sourceSlot)).symm.trans (heq_of_eq value)
      have readback : cast (congrArg (diagramRuleData Qctx R) inputType)
          (onDataCtx ((diagramRuleShape P).inputType .assemble sourceIndex) (values sourceIndex)) = rootValues x s :=
        eq_of_heq ((cast_heq _ _).trans (sourceRead.trans directRead))
      rw [readback] at placeholder
      exact placeholder)
    (show (PUnit.unit, diagramAssemblyInputsEquiv Qctx R (rootValues x)) ∈
      (wholeDiagramRules Qctx R).domain .assemble by
        change DiagramAssemblyDefined Qctx ((diagramAssemblyInputsEquiv Qctx R).symm
          (diagramAssemblyInputsEquiv Qctx R (rootValues x)))
        rw [Equiv.symm_apply_apply]
        exact target)
  change OpenRuleEvaluates (R := wholeDiagramRules Qctx R) (i := none) _ _ (diagramContextCandidate P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
    (diagramAssemblyCandidate P x source).toSemantic)
  rw [← diagramContextRootInputs_candidate P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x source]
  simpa only [wholeDiagramRules, Equiv.symm_apply_apply] using evaluated

/-- Retype a complete evaluated open tree and each original placeholder
along one actual type equality. This transport preserves the original tree,
its parameter values and its evaluation; it supplies no rule soundness premise. -/
private theorem openRuleEvaluates_constant_cast
    {S : RuleShape.{u}} {D : RuleData.{u,u} S} {ι : Type wCtx}
    {s t : S.TypeName} (same : s = t)
    {inputs : ι → D.Data s} {e : OpenRuleExpr D (fun _ : ι => s) s} {x : D.Data s}
    (evaluated : OpenRuleEvaluates (R := D) (Γ := fun _ : ι => s) inputs e x) :
    OpenRuleEvaluates (R := D) (Γ := fun _ : ι => t)
      (fun j => cast (congrArg D.Data same) (inputs j))
      (cast (congrArg (fun i : S.TypeName => OpenRuleExpr D (fun _ : ι => i) i) same) e)
      (cast (congrArg D.Data same) x) := by
  cases same
  exact evaluated

/-- All original primitive rules are sound under the actual heterogeneous
whole-context substitution. Final root obligations are proved from their
original domains; no complete target candidate or equivalence is assumed. -/
theorem diagramContextSubstitution_sound : RuleExpressionSubstitutionSound subCtx onDataCtx := by
  classical
  intro r p values defined
  cases r with
  | vertex v r =>
    cases r with
    | arithmetic s a =>
      by_cases h : ambientSlotKept P U v s
      · have same : (some (.inl ⟨v, some (ambientSlotSelect P U v s h)⟩) : DiagramRuleType Qctx) =
            onTypeCtx (some (.inl ⟨v, some s⟩)) := by
          simp only [diagramContextRuleType, dif_pos h]
        have original := (ambientArithmeticSubstitution_sound P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport v s h) a p values (Set.mem_univ _)
        have transported := openRuleEvaluates_constant_cast (D := wholeDiagramRules Qctx R) same original
        simpa only [diagramContextSubstitution, diagramRuleShape, primitiveRecordShape,
          dif_pos h, diagramContextRuleData, eq_mpr_eq_cast] using transported
      · have same : (some (.inr PUnit.unit) : DiagramRuleType Qctx) =
            onTypeCtx (some (.inl ⟨v, some s⟩)) := by
          simp only [diagramContextRuleType, dif_neg h]
        have original := OpenRuleEvaluates.app (R := wholeDiagramRules Qctx R)
          (Γ := fun _ : Fin (arithmeticShape.arity a) => some (.inr PUnit.unit))
          (inputs := fun _ => (0 : R)) DiagramRule.scalar (0 : R)
          (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (Set.mem_univ _)
        have transported := openRuleEvaluates_constant_cast (D := wholeDiagramRules Qctx R) same original
        simpa only [diagramContextSubstitution, diagramRuleShape, primitiveRecordShape,
          dif_neg h, diagramContextRuleData, eq_mpr_eq_cast] using transported
    | assemble => exact diagramContextVertexTree_sound P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v p values defined
  | scalar =>
    exact OpenRuleEvaluates.app (R := wholeDiagramRules Qctx R) .scalar p
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (Set.mem_univ _)
  | assemble => exact diagramContextRootTree_sound P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport p values defined

/-- Actual closed trees, including every assembled whole candidate, evaluate
by the original context data action after genuine heterogeneous substitution. -/
theorem diagramContextSubstitution_evaluates
    {t : DiagramRuleType P} {e : RuleExpr (wholeDiagramRules P R) t}
    {x : diagramRuleData P R t} (evaluated : RuleEvaluates e x) :
    RuleEvaluates ((subCtx).expression e) (onDataCtx t x) :=
  (subCtx).expression_evaluates onDataCtx
    (diagramContextSubstitution_sound P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport) evaluated

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxCandidate" => diagramContextCandidate P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxSemantic" => diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxFunctor" => diagramContextFunctor P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- The full constructed context candidate commutes with every coefficient
map. The whole raw-coordinate square gives all data entries; the same actual
unit values then give inverse equality over arbitrary, possibly zero, rings. -/
theorem diagramContextCandidate_baseChange (D : SemanticDiagram P R) (b : R →ₐ[k] S) :
    ctxCandidate ((semanticDiagramCoefficientFunctor b).obj D) = (ctxCandidate D).mapCoefficients b := by
  have data : (ctxCandidate ((semanticDiagramCoefficientFunctor b).obj D)).data =
      ((ctxCandidate D).mapCoefficients b).data := by
    apply ((Qctx).rawCoordinateEquiv S).injective
    have changed := diagramContextNaturalData_coordinates P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport ((semanticDiagramCoefficientFunctor b).obj D)
    have original := diagramContextNaturalData_coordinates P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport D
    have scalar := selectedDiagramRawCoordinates_baseChange P U trees closed D b
    have mapped := PolynomialDiagramSpec.RawData.mapCoefficients_coordinates (ctxCandidate D).data b
    exact changed.trans (scalar.trans
      ((congrArg (fun values => fun c => b (values c)) original).symm.trans mapped.symm))
  apply CandidateDiagram.eq_of_data_inverse_eq data
  funext i
  have left := (ctxCandidate ((semanticDiagramCoefficientFunctor b).obj D)).unitEquation i
  have right := ((ctxCandidate D).mapCoefficients b).unitEquation i
  rw [data] at left
  exact inverseScalar_unique left right

/-- The same whole coefficient/context square holds at the original
independent native semantic objects, rather than only their coefficient images. -/
theorem diagramContextSemantic_baseChange (D : SemanticDiagram P R) (b : R →ₐ[k] S) :
    ctxSemantic ((semanticDiagramCoefficientFunctor b).obj D) =
      (semanticDiagramCoefficientFunctor b).obj (ctxSemantic D) := by
  have same := congrArg (fun c : CandidateDiagram Qctx S => c.toSemantic)
    (diagramContextCandidate_baseChange P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D b)
  have recovered := diagramContextCandidate_evaluate P U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport ((semanticDiagramCoefficientFunctor b).obj D)
  exact recovered.symm.trans same

/-- Every full GL comparison retains its exact original component at each
selected sort. Both its original forward and inverse family determine this
matrix unit, so no rank equality is inferred from invertibility. -/
theorem diagramContextComparison_matrices {D E : SemanticDiagram P R}
    (a : WholeDiagramComparison D E) (v : P.shape.Vertex) (s : Selected.SortName (U v)) :
    (diagramContextComparison P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport a).matrices v s =
      a.matrices v s.val := rfl

/-- Equality of full original matrices transfers across prescribed whole
object equalities without inserting an additional basis matrix. -/
private theorem comparisonHEq_of_matrices {A : Type u} [CommRing A] [Algebra k A]
    {P : PolynomialDiagramSpec k} {D E D' E' : SemanticDiagram P A}
    (p : D = D') (q : E = E') (a : D ⟶ E) (b : D' ⟶ E')
    (same : a.matrices = b.matrices) : HEq a b := by
  cases p
  cases q
  exact heq_of_eq (WholeDiagramComparison.matrices_injective same)

/-- Coefficient change and actual context restriction commute on all full
native whole comparisons. The one original vertex GL is used simultaneously
at every occurrence; both coefficient families and their original coherence
maps are those of the existing semantic coefficient functor. -/
theorem diagramContextFunctor_baseChange (b : R →ₐ[k] S) :
    ctxFunctor ⋙ semanticDiagramCoefficientFunctor b =
      semanticDiagramCoefficientFunctor b ⋙ ctxFunctor := by
  apply Functor.hext
  · intro D
    exact (diagramContextSemantic_baseChange P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D b).symm
  · intro D E a
    apply comparisonHEq_of_matrices
      (diagramContextSemantic_baseChange P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D b).symm
      (diagramContextSemantic_baseChange P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E b).symm
    funext v s
    change ((semanticDiagramCoefficientFunctor (P := Qctx) b).map
      (diagramContextComparison (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport a)).matrices v s =
      (diagramContextComparison (R := S) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
        ((semanticDiagramCoefficientFunctor (P := P) b).map a)).matrices v s
    rw [semanticDiagramCoefficientFunctor_map_matrices]
    change Matrix.GeneralLinearGroup.map b.toRingHom
      ((diagramContextComparison (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport a).matrices v s) =
      (diagramContextComparison (R := S) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
        ((semanticDiagramCoefficientFunctor (P := P) b).map a)).matrices v s
    rw [diagramContextComparison_matrices, diagramContextComparison_matrices,
      semanticDiagramCoefficientFunctor_map_matrices]
    rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "subCtx" => diagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "onDataCtx" => diagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "soundCtx" => diagramContextSubstitution_sound (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "candidateCtx" => candidateDiagramContextFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- The target syntax object is the actual heterogeneous substitution of
the original tree, including its actual retained assembly nodes. Evaluation
quotes are not substituted for the original generated source tree. -/
def diagramContextSyntaxObject
    (x : SyntaxGroupoid (wholeDiagramPresentation P (R := R))) :
    SyntaxGroupoid (wholeDiagramPresentation Qctx (R := R)) :=
  (CategoryTheory.Quotient.functor (RecordComparisonRelation (wholeDiagramRules Qctx R))).obj
    ((Quiver.FreeGroupoid.of
      (RuleVertex (RuleComparisonGraph.recordArrows (wholeDiagramRules Qctx R)))).obj
        ⟨(subCtx).candidate onDataCtx soundCtx x.as.as.candidate⟩)

/-- The actual substituted tree evaluates to the same native-derived
candidate action used for all original comparison arrows. -/
theorem diagramContextSyntaxObject_evaluation
    (x : SyntaxGroupoid (wholeDiagramPresentation P (R := R))) :
    (wholeDiagramNormalFormFunctor Qctx (R := R)).obj
      (diagramContextSyntaxObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x) =
      (wholeDiagramNormalFormFunctor P (R := R) ⋙ candidateCtx).obj x :=
  (subCtx).eval_candidate onDataCtx soundCtx x.as.as.candidate

/-- Transport every original comparison word through the established
normal-form full-Hom correspondence. Its endpoints are the actual substituted
trees, and its label is the full simultaneous native context comparison. -/
def diagramContextSyntaxArrow
    {x y : SyntaxGroupoid (wholeDiagramPresentation P (R := R))} (f : x ⟶ y) :
    diagramContextSyntaxObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x ⟶
      diagramContextSyntaxObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport y :=
  (wholeDiagramNormalFormFullyFaithful Qctx).preimage
    (eqToHom (diagramContextSyntaxObject_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x) ≫
      (wholeDiagramNormalFormFunctor P (R := R) ⋙ candidateCtx).map f ≫
        eqToHom (diagramContextSyntaxObject_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport y).symm)

/-- Full-Hom recovery yields the complete evaluated context comparison,
transported only at the actual substituted endpoints. All original words,
including products and inverses, are covered by this same statement. -/
theorem diagramContextSyntaxArrow_evaluation
    {x y : SyntaxGroupoid (wholeDiagramPresentation P (R := R))} (f : x ⟶ y) :
    (wholeDiagramNormalFormFunctor Qctx (R := R)).map
      (diagramContextSyntaxArrow P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport f) ≍
        (wholeDiagramNormalFormFunctor P (R := R) ⋙ candidateCtx).map f := by
  rw [diagramContextSyntaxArrow, (wholeDiagramNormalFormFullyFaithful Qctx).map_preimage]
  exact (conj_eqToHom_iff_heq _ _
    (diagramContextSyntaxObject_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport x)
    (diagramContextSyntaxObject_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport y)).1 rfl

/-- The existing faithful division construction proves all syntax functor
laws from actual substituted objects and full evaluated comparison arrows.
No new word reduction or comparison normal form is introduced. -/
def diagramContextSyntaxFunctor :
    SyntaxGroupoid (wholeDiagramPresentation P (R := R)) ⥤
      SyntaxGroupoid (wholeDiagramPresentation Qctx (R := R)) :=
  Functor.Faithful.div (wholeDiagramNormalFormFunctor P (R := R) ⋙ candidateCtx)
    (wholeDiagramNormalFormFunctor Qctx (R := R))
    (diagramContextSyntaxObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
    (diagramContextSyntaxObject_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
    (diagramContextSyntaxArrow P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)
    (fun {_ _} {f} => diagramContextSyntaxArrow_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport f)

/-- Evaluation and context transport commute on the entire actual syntax
functor, hence on every source object and every generated comparison word. -/
theorem diagramContextSyntaxFunctor_evaluation :
    diagramContextSyntaxFunctor P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport ⋙
      wholeDiagramNormalFormFunctor Qctx (R := R) = wholeDiagramNormalFormFunctor P (R := R) ⋙ candidateCtx := by
  apply Functor.hext
  · exact diagramContextSyntaxObject_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  · intro x y f
    exact diagramContextSyntaxArrow_evaluation P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport f

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Actual heterogeneous tree transport and independent native evaluation
commute on all original words. The original generic extraction counit removes
only the coefficient presentation introduced by the existing equivalence. -/
def diagramContextNativeEvaluationIso :
    diagramContextSyntaxFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport ⋙
      wholeDiagramEvaluation Qctx ≅
        wholeDiagramEvaluation P ⋙
          diagramContextFunctor P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport := by
  let F := diagramContextSyntaxFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  let N := wholeDiagramNormalFormFunctor Qctx (R := R)
  let E := candidateDiagramEvaluation (P := Qctx) (R := R)
  let C := diagramContextFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  have evaluated := CategoryTheory.Functor.isoWhiskerRight
    (eqToIso (diagramContextSyntaxFunctor_evaluation (R := R) P U trees closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport)) E
  have extracted := CategoryTheory.Functor.isoWhiskerLeft (wholeDiagramEvaluation P ⋙ C)
    (semanticDiagramExtractionIso (P := Qctx) (R := R))
  exact (Functor.associator F N E).symm ≪≫ evaluated ≪≫ extracted ≪≫
    Functor.rightUnitor (wholeDiagramEvaluation P ⋙ C)

/-- Coefficient and context transport commute on the entire actual syntax
via a natural isomorphism. Its native comparison uses the proved whole square
and the original coefficient evaluation isomorphism on every native comparison.
No equality of independently generated arithmetic tree presentations is assumed. -/
def diagramContextSyntaxCoefficientIso (b : R →ₐ[k] S) :
    diagramContextSyntaxFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport ⋙
      wholeDiagramSyntaxCoefficientTransport (P := Qctx) b ≅
    wholeDiagramSyntaxCoefficientTransport (P := P) b ⋙
      diagramContextSyntaxFunctor (R := S) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport := by
  let C₀ := diagramContextSyntaxFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  let C₁ := diagramContextSyntaxFunctor (R := S) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  let Qb := wholeDiagramSyntaxCoefficientTransport (P := Qctx) b
  let Pb := wholeDiagramSyntaxCoefficientTransport (P := P) b
  let E₀ := wholeDiagramEvaluation P (R := R)
  let E₁ := wholeDiagramEvaluation P (R := S)
  let G₀ := wholeDiagramEvaluation Qctx (R := R)
  let G₁ := wholeDiagramEvaluation Qctx (R := S)
  let N₀ := diagramContextFunctor (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  let N₁ := diagramContextFunctor (R := S) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
  let Qs := semanticDiagramCoefficientFunctor (P := Qctx) b
  let Ps := semanticDiagramCoefficientFunctor (P := P) b
  apply Functor.fullyFaithfulCancelRight G₁
  change (C₀ ⋙ Qb) ⋙ G₁ ≅ (Pb ⋙ C₁) ⋙ G₁
  exact Functor.associator C₀ Qb G₁ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft C₀ (wholeDiagramNativeCoefficientEvaluationIso (P := Qctx) b).symm ≪≫
    (Functor.associator C₀ G₀ Qs).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight
      (diagramContextNativeEvaluationIso (R := R) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport) Qs ≪≫
    Functor.associator E₀ N₀ Qs ≪≫
    CategoryTheory.Functor.isoWhiskerLeft E₀
      (eqToIso (diagramContextFunctor_baseChange P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport b)) ≪≫
    (Functor.associator E₀ Ps N₁).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (wholeDiagramNativeCoefficientEvaluationIso (P := P) b) N₁ ≪≫
    Functor.associator Pb E₁ N₁ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft Pb
      (diagramContextNativeEvaluationIso (R := S) P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport).symm ≪≫
    (Functor.associator Pb C₁ G₁).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
