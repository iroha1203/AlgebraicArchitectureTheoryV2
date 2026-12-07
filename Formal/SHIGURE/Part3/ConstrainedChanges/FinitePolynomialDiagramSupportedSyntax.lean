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
theorem selectedNames_matches [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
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
