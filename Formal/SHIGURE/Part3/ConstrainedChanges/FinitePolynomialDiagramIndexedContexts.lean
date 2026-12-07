import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Groupoid.Discrete
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts
import Mathlib.CategoryTheory.Products.Basic

/-! # Supported contexts for original indexed polynomial diagrams

Retype the selected interpretations while retaining their original derivation
trees. Construct the context theory and name index from the original supported
representatives, and substitute the original arithmetic trees on that index.
The point and rank readouts connect these constructions to the original
vertex models and full state matrices.
-/

universe u
noncomputable section
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates


variable {k : Type u} [CommRing k] {I : Type u}
  (P Q : I → PolynomialDiagramSpec k)
  (R : Type u) [CommRing R] [Algebra k R]

/-- The original unary tagging rule keeps its one original placeholder;
only its proved output-type equality is transported. -/
def indexedDiagramRootTree (i : I) (t : DiagramRuleType (Q i))
    (root : t = none) (p : (indexedDiagramRules Q R).Parameter (Sum.inr i)) :
    OpenRuleExpr (indexedDiagramRules Q R)
      (fun _ : Fin 1 => some ⟨i, t⟩) none := by
  cases root
  exact OpenRuleExpr.app (R := indexedDiagramRules Q R) (Sum.inr i) p
    (fun j => OpenRuleExpr.var j)

/-- The unary root reads the same single supplied value after the original
output-type transport, with no candidate quote or replacement input. -/
theorem indexedDiagramRootTree_evaluates (i : I) (t : DiagramRuleType (Q i))
    (root : t = none) (p : (indexedDiagramRules Q R).Parameter (Sum.inr i))
    (values : (j : Fin 1) → (wholeDiagramRules (Q i) R).Data t) :
    OpenRuleEvaluates (R := indexedDiagramRules Q R)
      (Γ := fun _ : Fin 1 => some ⟨i, t⟩) values
      (indexedDiagramRootTree Q R i t root p)
      (⟨i, cast (congrArg (wholeDiagramRules (Q i) R).Data root)
        (values ⟨0, by decide⟩)⟩ : IndexedDiagramCandidate Q R) := by
  cases root
  exact OpenRuleEvaluates.app (R := indexedDiagramRules Q R) (Sum.inr i) p
    (fun j => OpenRuleExpr.var j) values (fun j => OpenRuleEvaluates.var j)
    (Set.mem_univ _)

variable
  (F : (i : I) → RuleExpressionSubstitution (wholeDiagramRules (P i) R)
    (wholeDiagramRules (Q i) R))
  (rootEq : ∀ i, (F i).onType none = none)

/-- Each fiber's original replacement tree is embedded into the target indexed
arithmetic; the unary root keeps its original unique input position. -/
def indexedDiagramSubstitutionLift :
    RuleExpressionSubstitution (indexedDiagramRules P R) (indexedDiagramRules Q R) where
  onType
    | some ⟨i, t⟩ => some ⟨i, (F i).onType t⟩
    | none => none
  rule
    | .inl ⟨i, r⟩, p =>
        ((F i).rule r p).translate (indexedDiagramSubstitution Q R i)
    | .inr i, p =>
        indexedDiagramRootTree Q R i ((F i).onType none) (rootEq i) p

/-- Every old arithmetic rule is the actual old open tree translated into the
indexed target; no evaluation quote is used in this syntactic readout. -/
theorem indexedDiagramSubstitutionLift_fiber_rule (i : I)
    (r : DiagramRule (P i)) (p : (wholeDiagramRules (P i) R).Parameter r) :
    (indexedDiagramSubstitutionLift P Q R F rootEq).rule (.inl ⟨i, r⟩) p =
      ((F i).rule r p).translate (indexedDiagramSubstitution Q R i) := rfl

/-- The common-output rule is the original unary root with the same one
placeholder and the supplied equality of its original output type. -/
theorem indexedDiagramSubstitutionLift_root_rule (i : I)
    (p : (indexedDiagramRules P R).Parameter (Sum.inr i)) :
    (indexedDiagramSubstitutionLift P Q R F rootEq).rule (Sum.inr i) p =
      indexedDiagramRootTree Q R i ((F i).onType none) (rootEq i) p := rfl

variable
  (onData : (i : I) → (t : DiagramRuleType (P i)) →
    (wholeDiagramRules (P i) R).Data t → (wholeDiagramRules (Q i) R).Data ((F i).onType t))

/-- The indexed value action preserves each translation index and applies only
its original fiber action; output equality transports the same whole value. -/
def indexedDiagramSubstitutionLiftData : (t : IndexedDiagramRuleType P) →
    (indexedDiagramRules P R).Data t → (indexedDiagramRules Q R).Data
      ((indexedDiagramSubstitutionLift P Q R F rootEq).onType t)
  | some ⟨i, t⟩, x => onData i t x
  | none, c => ⟨c.1, cast (congrArg (wholeDiagramRules (Q c.1) R).Data (rootEq c.1))
      (onData c.1 none c.2)⟩

/-- Primitive soundness is generated from each original fiber's domain checks
and actual replacement-tree evaluation, including the single root input. -/
theorem indexedDiagramSubstitutionLift_sound
    (sound : ∀ i, RuleExpressionSubstitutionSound (F i) (onData i)) :
    RuleExpressionSubstitutionSound (indexedDiagramSubstitutionLift P Q R F rootEq)
      (indexedDiagramSubstitutionLiftData P Q R F rootEq onData) := by
  intro r p values defined
  cases r with
  | inl r =>
      rcases r with ⟨i, r⟩
      exact (sound i r p values defined).translate (indexedDiagramSubstitution Q R i)
        (fun _ x => x) (indexedDiagramSubstitution_sound Q R i)
  | inr i =>
      exact indexedDiagramRootTree_evaluates Q R i ((F i).onType none) (rootEq i) p
        (fun j => onData i none (values j))

/-- Every defined original indexed tree is mapped by this actual substitution;
its output is the original fiber value action, never a fresh quoted tree. -/
theorem indexedDiagramSubstitutionLift_candidate
    (sound : ∀ i, RuleExpressionSubstitutionSound (F i) (onData i))
    {t : IndexedDiagramRuleType P} (e : RuleCandidate (indexedDiagramRules P R) t) :
    ((indexedDiagramSubstitutionLift P Q R F rootEq).candidate
      (indexedDiagramSubstitutionLiftData P Q R F rootEq onData)
      (indexedDiagramSubstitutionLift_sound P Q R F rootEq onData sound) e).eval =
        indexedDiagramSubstitutionLiftData P Q R F rootEq onData t e.eval :=
  (indexedDiagramSubstitutionLift P Q R F rootEq).eval_candidate
    (indexedDiagramSubstitutionLiftData P Q R F rootEq onData)
    (indexedDiagramSubstitutionLift_sound P Q R F rootEq onData sound) e

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates


variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} (P : I → PolynomialDiagramSpec k)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

/-- The actual original supported-context restriction is performed separately
at every translation index with all its authored path trees and conditions. -/
def indexedDiagramContextSpecs (i : I) : PolynomialDiagramSpec k :=
  supportedDiagramSpec (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)

local notation "Qctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- Actual Ctx transport substitutes each original heterogeneous open tree
and preserves the original indexed unary root's one placeholder. -/
def indexedDiagramContextSubstitution :
    RuleExpressionSubstitution (indexedDiagramRules P R) (indexedDiagramRules Qctx R) :=
  indexedDiagramSubstitutionLift P Qctx R
    (fun i => diagramContextSubstitution (R := R) (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i))
    (fun _ => rfl)

/-- The value action is the actual original supported Ctx action at every
fiber and all intermediate arithmetic types, retaining the translation index. -/
def indexedDiagramContextRuleData : (t : IndexedDiagramRuleType P) →
    (indexedDiagramRules P R).Data t → (indexedDiagramRules Qctx R).Data
      ((indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport).onType t) :=
  indexedDiagramSubstitutionLiftData P Qctx R
    (fun i => diagramContextSubstitution (R := R) (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i))
    (fun _ => rfl)
    (fun i => diagramContextRuleData (R := R) (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i))

/-- The original Ctx primitive soundness is discharged for every fiber;
there is no completed-target, whole-Hom or evaluation-equivalence premise. -/
theorem indexedDiagramContextSubstitution_sound :
    RuleExpressionSubstitutionSound
      (indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport)
      (indexedDiagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport) :=
  indexedDiagramSubstitutionLift_sound P Qctx R
    (fun i => diagramContextSubstitution (R := R) (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i))
    (fun _ => rfl)
    (fun i => diagramContextRuleData (R := R) (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i))
    (fun i => diagramContextSubstitution_sound (R := R) (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i))

/-- Each actual arithmetic fiber rule is its original Ctx open tree embedded
node-for-node into the target indexed grammar, without quoting its output. -/
theorem indexedDiagramContextSubstitution_fiber_rule (i : I) (r : DiagramRule (P i))
    (p : (wholeDiagramRules (P i) R).Parameter r) :
    (indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport).rule (.inl ⟨i, r⟩) p =
      ((diagramContextSubstitution (R := R) (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)).rule r p).translate
          (indexedDiagramSubstitution Qctx R i) := rfl

/-- The actual Ctx unary root retains its single original typed placeholder
and original root parameter; only the original fiber subtree is substituted. -/
theorem indexedDiagramContextSubstitution_root_rule (i : I)
    (p : (indexedDiagramRules P R).Parameter (Sum.inr i)) :
    (indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport).rule (Sum.inr i) p =
      OpenRuleExpr.app (R := indexedDiagramRules Qctx R) (Sum.inr i) p
        (fun j => OpenRuleExpr.var j) := rfl

/-- Evaluation of every original defined indexed arithmetic tree is preserved
by the actual Ctx substitution and its discharged original primitive soundness. -/
theorem indexedDiagramContextSubstitution_evaluates
    {t : IndexedDiagramRuleType P}
    {e : RuleExpr (indexedDiagramRules P R) t} {x : (indexedDiagramRules P R).Data t}
    (evaluated : RuleEvaluates e x) :
    RuleEvaluates
      ((indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport).expression e)
      (indexedDiagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport t x) :=
  (indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport).expression_evaluates
    (indexedDiagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport)
    (indexedDiagramContextSubstitution_sound (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport) evaluated

/-- The common output remains exactly the common output type under Ctx. -/
theorem indexedDiagramContextSubstitution_output :
    (indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport).onType none = none := rfl

/-- A substituted original indexed candidate keeps its original index and
has precisely the actual original Ctx value, including full coefficients,
parameters and inverse-unit entries from the original native input. -/
theorem indexedDiagramContextSubstitution_candidate
    (e : RuleCandidate (indexedDiagramRules P R) none) :
    ((indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport).candidate
      (indexedDiagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport)
      (indexedDiagramContextSubstitution_sound (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport) e).eval =
      (⟨e.eval.1,
        diagramContextCandidate (R := R) (P e.eval.1) (U e.eval.1) (trees e.eval.1) (closed e.eval.1)
          (fixedSorts e.eval.1) (fixedTotals e.eval.1) (fixedQuantities e.eval.1)
          (extraSupport e.eval.1) (unitSupport e.eval.1) e.eval.2.toSemantic⟩ :
        IndexedDiagramCandidate Qctx R) :=
  (indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport).eval_candidate
    (indexedDiagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport)
    (indexedDiagramContextSubstitution_sound (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport) e

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialTotalTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P Q : PolynomialDiagramSpec k} {a : P.shape.Vertex} {b : Q.shape.Vertex}

/-- At the specified original representative, extracting a primitive change
keeps every original state coordinate, with its prescribed rank transport. -/
theorem crossDiagramOriginalHomEquiv_rank_coordinate
    (I : Interpretation (P.theory a) (Q.theory b))
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (h : {h : diagramTotalModel D a ⟶ diagramTotalModel E b //
      h.base = ObjectProperty.homMk (Theory.ofInterpretation I)})
    (endpointSame : (((polynomialTotalSemantics R).map h.val.base.op.toLoc).toFunctor.obj
      (diagramTotalModel E b).fiber).1 = (diagramTotalModel D a).fiber.1)
    (originalSame : Q.rank b ∘ I.onSort = P.rank a)
    (K : Type u) [CommRing K] [Algebra R K]
    (s : (P.theory a).signature.SortType) (x : Fin (P.rank a s) → K)
    (j : Fin (P.rank a s)) :
    h.val.fiber.val.app K s x (Fin.cast (congrFun endpointSame.symm s) j) =
      (crossDiagramOriginalHomEquiv I D E h).val.app K s x
        (Fin.cast (congrFun originalSame.symm s) j) := by
  rcases h with ⟨⟨base, state⟩, baseEq⟩
  cases baseEq
  rfl

/-- The full GL extracted from an arbitrary original whole Iso acts by the
very same original cross-diagram primitive Hom on every algebra and coordinate.
The authored representative, its base equality and both original rank proofs
are retained; no native-image condition is assumed. -/
theorem crossDiagramOriginalHomEquiv_endpoint_matrices
    (I : Interpretation (P.theory a) (Q.theory b))
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (e : diagramTotalModel D a ≅ diagramTotalModel E b)
    (baseEq : e.hom.base = ObjectProperty.homMk (Theory.ofInterpretation I))
    (endpointSame : (((polynomialTotalSemantics R).map e.hom.base.op.toLoc).toFunctor.obj
      (diagramTotalModel E b).fiber).1 = (diagramTotalModel D a).fiber.1)
    (originalSame : Q.rank b ∘ I.onSort = P.rank a)
    (K : Type u) [CommRing K] [Algebra R K]
    (s : (P.theory a).signature.SortType) (x : Fin (P.rank a s) → K)
    (j : Fin (P.rank a s)) :
    (polynomialEndpointMatrices (TotalEndpointIso.ofIso e) endpointSame).natural.app K s x j =
      (crossDiagramOriginalHomEquiv I D E ⟨e.hom, baseEq⟩).val.app K s x
        (Fin.cast (congrFun originalSame.symm s) j) := by
  have point := isoAtRankMatrices_hom endpointSame
    (TotalEndpointIso.ofIso e).stateIso K s x j
  rw [TotalEndpointIso.ofIso_stateIso_hom] at point
  exact point.trans (crossDiagramOriginalHomEquiv_rank_coordinate
    I D E ⟨e.hom, baseEq⟩ endpointSame originalSame K s x j)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (C : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (C i).shape = Q) (F : TheoryIndex (I := I) Q)
  (objects : ∀ (i : I) (v : Q.Vertex), (F.theory v).obj i = theoryAtShape (C i) Q (same i) v)

/-- Present the derived supported theory functor at the literal original
selected finite-specification objects. Only object equality is transported. -/
def contextTheoryOnSpecs (v : Q.Vertex) : I ⥤ PolynomialTheory.{u} where
  obj i := theoryAtShape (C i) Q (same i) v
  map {i j} φ := eqToHom (objects i v).symm ≫ (F.theory v).map φ ≫ eqToHom (objects j v)
  map_id i := by
    rw [(F.theory v).map_id]
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp φ ψ := by
    rw [(F.theory v).map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The original supported theory action and its literal-specification
presentation are naturally isomorphic by those same object equalities. -/
def contextTheoryOnSpecsIso (v : Q.Vertex) : F.theory v ≅ contextTheoryOnSpecs C Q same F objects v :=
  NatIso.ofComponents (fun i => eqToIso (objects i v)) (fun {i j} φ => by
    change (F.theory v).map φ ≫ eqToHom (objects j v) =
      eqToHom (objects i v) ≫ eqToHom (objects i v).symm ≫
        (F.theory v).map φ ≫ eqToHom (objects j v)
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])

/-- The same original supported generator is reused at its two literal
selected objects. Naturality retains the complete original mixed theory square. -/
def contextTheoryEdgeOnSpecs (e : Q.Edge) :
    contextTheoryOnSpecs C Q same F objects e.1 ⟶
      contextTheoryOnSpecs C Q same F objects e.2.1 :=
  (contextTheoryOnSpecsIso C Q same F objects e.1).inv ≫ F.edgeTheory e ≫
    (contextTheoryOnSpecsIso C Q same F objects e.2.1).hom

variable (edges : ∀ (i : I) (e : Q.Edge),
  theoryEdgeAtShape (C i) Q (same i) e = (contextTheoryEdgeOnSpecs C Q same F objects e).app i)

/-- The actual selected finite inputs receive their original theory index.
Its generator agreement is discharged from the original stored edge trees
when this construction is applied, before native context maps are assembled. -/
def contextOriginalTheoryIndexOf : OriginalTheoryIndex C Q same where
  map φ v := (contextTheoryOnSpecs C Q same F objects v).map φ
  map_id i v := (contextTheoryOnSpecs C Q same F objects v).map_id i
  map_comp φ ψ v := (contextTheoryOnSpecs C Q same F objects v).map_comp φ ψ
  square {i j} φ e := by
    rw [edges i e, edges j e]
    exact (contextTheoryEdgeOnSpecs C Q same F objects e).naturality φ

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} {a : P.shape.Vertex}

/-- The actual literal selected-equation theory, independently of a model. -/
def contextSelectedPolynomialTheory (U : DeclarationContext (diagramPresentation P a)) :
    PolynomialTheory.{u} := ⟨equationTheory (selectedEquation U), inferInstance, inferInstance⟩

variable (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Cspec" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- The common-shape theory of the actual supported input is the same
original selected equation theory, with no additional theory action. -/
theorem supportedTheoryAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) :
    theoryAtShape Cspec S same v = contextSelectedPolynomialTheory
      (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v)) := by
  cases same
  rfl

/-- A whole original generator equality transports the same restricted
program and proof trees; selection proofs are propositions only. -/
theorem supportedTheoryEdgeAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (e : S.Edge)
    (J : Interpretation
      (P.theory (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) e.1))
      (P.theory (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) e.2.1)))
    (tree : HEq J (P.interpretation (originalEdgeFromShape P S same e)))
    (support : RepresentativeSupported (crossDiagramInterpretation J)
      (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) e.1))
      (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) e.2.1))) :
    theoryEdgeAtShape Cspec S same e =
      eqToHom (supportedTheoryAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport S same e.1) ≫
      ObjectProperty.homMk (Theory.ofInterpretation (crossSelectedEquationInterpretation
        (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) e.1))
        (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) e.2.1))
          support.restrictedInterpretation)) ≫
      eqToHom (supportedTheoryAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport S same e.2.1).symm := by
  cases same
  have raw : J = P.interpretation e := eq_of_heq tree
  subst J
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- The raw original representatives and supports determine the actual
restricted theory graph on the original index and finite shape. -/
def indexedContextTheoryData (A : IndexedContextInput P Q same T U) : TheoryIndex (I := I) Q :=
  indexedOriginalContextTheoryIndex P Q same A.representatives U A.supported

/-- The original chosen-context objects are the literal equation theories
of the same actual supported finite input at every original index. -/
theorem indexedContextTheoryObjects (A : IndexedContextInput P Q same T U) (i : I) (v : Q.Vertex) :
    ((indexedContextTheoryData P Q same T U A).theory v).obj i =
      theoryAtShape (Cctx i) Q (same i) v :=
  (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
    Q (same i) v).symm

/-- Every literal selected generator agrees with the restricted original
product generator because its original stored representative is the same
whole Pi interpretation, including its authored derivation nodes. -/
theorem indexedContextTheoryEdges (A : IndexedContextInput P Q same T U) (i : I) (e : Q.Edge) :
    theoryEdgeAtShape (Cctx i) Q (same i) e =
      (contextTheoryEdgeOnSpecs Cctx Q same (indexedContextTheoryData P Q same T U A)
        (indexedContextTheoryObjects P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport A) e).app i := by
  change theoryEdgeAtShape (Cctx i) Q (same i) e =
    eqToHom (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
      Q (same i) e.1) ≫
    ObjectProperty.homMk (Theory.ofInterpretation (crossSelectedEquationInterpretation
      (U i (originalVertexFromShape P Q same i e.1))
      (U i (originalVertexFromShape P Q same i e.2.1))
      (A.supported.representative
        (⟨𝟙 i,e.2.2.toPath⟩ : (⟨i,e.1⟩ : I × Paths Q.Vertex) ⟶ ⟨i,e.2.1⟩)).restrictedInterpretation)) ≫
    eqToHom (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
      Q (same i) e.2.1).symm
  exact supportedTheoryEdgeAtShape (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
    Q (same i) e
    (A.representatives.representative
      (⟨𝟙 i,e.2.2.toPath⟩ : (⟨i,e.1⟩ : I × Paths Q.Vertex) ⟶ ⟨i,e.2.1⟩))
    (A.edge_tree i e) (A.supported.representative
      (⟨𝟙 i,e.2.2.toPath⟩ : (⟨i,e.1⟩ : I × Paths Q.Vertex) ⟶ ⟨i,e.2.1⟩))

/-- Original raw representatives and their original supports construct the
entire theory index of the actual supported finite specifications. The input
contains neither this target functor nor a target equivalence certificate. -/
def indexedContextOriginalTheoryIndex (A : IndexedContextInput P Q same T U) :
    OriginalTheoryIndex Cctx Q same :=
  contextOriginalTheoryIndexOf Cctx Q same (indexedContextTheoryData P Q same T U A)
    (indexedContextTheoryObjects P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport A)
    (indexedContextTheoryEdges P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport A)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Cspec" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- Forget only original retained-sort witnesses in the same common shape. -/
def contextSortForget (S : FiniteDiagramPresentation.{u}) (same : P.shape = S) (v : S.Vertex) :
    (theoryAtShape Cspec S same v).obj.signature.SortType →
      (theoryAtShape P S same v).obj.signature.SortType := by
  cases same
  exact Subtype.val

/-- An actual original retained sort is determined by its original name. -/
theorem contextSortForget_injective (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) :
    Function.Injective (contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport S same v) := by
  cases same
  exact Subtype.val_injective

/-- Every selected rank is that same original prescribed rank at the original
sort. This holds at zero rank and does not use module invertibility. -/
theorem contextRankAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S) (v : S.Vertex) :
    rankAtShape Cspec S same v = rankAtShape P S same v ∘
      contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport S same v := by
  cases same
  rfl

/-- Common-shape shared-source names are exactly the retained original names. -/
def contextSharedSourceNamesAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) : SharedSourceNames Cspec S same v ≃
      {p : SharedSourceNames P S same v // p ∈ sharedSourceNamesKept P U S same v} := by
  cases same
  exact contextSharedSourceNamesEquiv P U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport v

/-- Common-shape shared-target names retain their original source declarations. -/
def contextSharedTargetNamesAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) : SharedTargetNames Cspec S same v ≃
      {p : SharedTargetNames P S same v // p ∈ sharedTargetNamesKept P U S same v} := by
  cases same
  exact contextSharedTargetNamesEquiv P U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport v

/-- Every original fixed-name occurrence is retained at the same common vertex. -/
def contextFixedNamesAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) : FixedNames Cspec S same v ≃ FixedNames P S same v := by
  cases same
  exact contextFixedNamesEquiv P U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport v

/-- Common-shape parameter names retain exactly their original declaration test. -/
def contextParameterNamesAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) : ParameterNames Cspec S same v ≃
      {p : ParameterNames P S same v // p ∈ parameterNamesKept P U S same v} := by
  cases same
  exact contextParameterNamesEquiv P U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport v

/-- The actual retained shared-source position is its same original sort. -/
theorem contextSharedSourceSortAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) (p : SharedSourceNames Cspec S same v) :
    contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport S same v
      (sharedSourceSort Cspec S same v p) =
      sharedSourceSort P S same v
        ((contextSharedSourceNamesAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport S same v) p).val := by
  cases same
  rcases p with ⟨⟨e,atVertex⟩,⟨⟨s,hs⟩,shared⟩⟩
  subst v
  rfl

/-- The target occurrence is the same original interpreted source sort;
canonical Law selection cannot introduce another target position. -/
theorem contextSharedTargetSortAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) (p : SharedTargetNames Cspec S same v) :
    contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport S same v
      (sharedTargetSort Cspec S same v p) =
      sharedTargetSort P S same v
        ((contextSharedTargetNamesAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport S same v) p).val := by
  cases same
  rcases p with ⟨⟨e,atVertex⟩,⟨⟨s,hs⟩,shared⟩⟩
  subst v
  rfl

/-- Every retained fixed-name sort reads back as the same original fixed sort. -/
theorem contextFixedSortAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) (p : FixedNames Cspec S same v) :
    contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport S same v
      (fixedSort Cspec S same v p) =
      fixedSort P S same v
        ((contextFixedNamesAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport S same v) p) := by
  cases same
  rcases p with ⟨⟨f,atVertex⟩,s⟩
  subst v
  rfl

/-- Every retained parameter position is its original parameter sort. -/
theorem contextParameterSortAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) (p : ParameterNames Cspec S same v) :
    contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport S same v
      (parameterSort Cspec S same v p) =
      parameterSort P S same v
        ((contextParameterNamesAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport S same v) p).val := by
  cases same
  rcases p with ⟨⟨p,hp⟩,atVertex⟩
  subst v
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

/-- Equality transport of a polynomial theory is equality transport of its
original sort names. No representative is chosen for this readout. -/
theorem polynomialSortMap_eqToHom {A B : PolynomialTheory.{u}} (same : A = B)
    (s : A.obj.signature.SortType) :
    Theory.sortMap (eqToHom same).hom s =
      cast (congrArg (fun T : PolynomialTheory.{u} => T.obj.signature.SortType) same) s := by
  cases same
  rfl

/-- Transport a whole original interpretation across two independent theory
equalities and read precisely the corresponding original sort casts. -/
theorem interpretationCast_onSort {S T S' T' : Theory.{u}}
    (source : S = S') (target : T = T') (J : Interpretation S T)
    (s : S'.signature.SortType) :
    (cast (congrArg₂ (fun A B : Theory.{u} => Interpretation A B) source target) J).onSort s =
      cast (congrArg (fun A : Theory.{u} => A.signature.SortType) target)
        (J.onSort (cast (congrArg (fun A : Theory.{u} => A.signature.SortType) source.symm) s)) := by
  cases source
  cases target
  rfl

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Cspec" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- Forgetting the actual selected sort is the original retained subtype
projection, conjugated only by its two common-shape presentation equalities. -/
theorem contextSortForget_cast (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) (s : (theoryAtShape Cspec S same v).obj.signature.SortType) :
    contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport S same v s =
      cast (congrArg (fun T : Theory.{u} => T.signature.SortType)
        (originalTheoryAtShape_eq P S same v).symm)
        (cast (congrArg (fun T : PolynomialTheory.{u} => T.obj.signature.SortType)
          (supportedTheoryAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
            extraSupport unitSupport S same v)) s).val := by
  cases same
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

local notation "CTctx" => indexedContextOriginalTheoryIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "sortForget" => fun (i : I) (v : Q.Vertex) =>
  contextSortForget (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i)
    (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v

/-- The selected index sort map is the same original α sort map on retained
sorts, with only the original common-shape equality transports inserted. -/
theorem indexedContextSortMapForget (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex)
    (s : (theoryAtShape (Cctx i) Q (same i) v).obj.signature.SortType) :
    sortForget j v (Theory.sortMap ((CTctx A).map φ v).hom s) =
      Theory.sortMap (T.theory.map φ v).hom (sortForget i v s) := by
  let raw := A.representatives.representative
    (⟨φ,𝟙 (show Paths Q.Vertex from v)⟩ : (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩)
  have originalMap := congrArg
    (fun f : theoryAtShape (P i) Q (same i) v ⟶ theoryAtShape (P j) Q (same j) v =>
      Theory.sortMap f.hom) (A.index_base φ v)
  have selectedMap : (CTctx A).map φ v =
      eqToHom (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
        Q (same i) v) ≫
      ObjectProperty.homMk (Theory.ofInterpretation (crossSelectedEquationInterpretation
        (U i (originalVertexFromShape P Q same i v))
        (U j (originalVertexFromShape P Q same j v))
        (A.supported.representative
          (⟨φ,𝟙 (show Paths Q.Vertex from v)⟩ :
            (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩)).restrictedInterpretation)) ≫
      eqToHom (supportedTheoryAtShape (P j) (U j) (trees j) (closed j)
        (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j)
        Q (same j) v).symm := rfl
  have sortReadout (t : Selected.SortName (U i (originalVertexFromShape P Q same i v))) :
      ((crossSelectedEquationInterpretation
        (U i (originalVertexFromShape P Q same i v))
        (U j (originalVertexFromShape P Q same j v))
        (A.supported.representative
          (⟨φ,𝟙 (show Paths Q.Vertex from v)⟩ :
            (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩)).restrictedInterpretation).onSort t).val =
        raw.onSort t.val :=
    RepresentativeSupported.restrictedInterpretation_onSort
      (A.supported.representative
        (⟨φ,𝟙 (show Paths Q.Vertex from v)⟩ :
          (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩)) t
  calc
    _ = (interpretationAtShape (P i) (P j) Q (same i) (same j) v v raw).onSort
        (sortForget i v s) := by
      rw [selectedMap]
      dsimp only
      rw [contextSortForget_cast (P j) (U j) (trees j) (closed j)
        (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j)]
      simp only [ObjectProperty.FullSubcategory.comp_hom, Theory.sortMap_comp,
        Function.comp_apply, polynomialSortMap_eqToHom, ObjectProperty.homMk,
        Theory.sortMap_ofInterpretation]
      unfold interpretationAtShape
      rw [interpretationCast_onSort
        (originalTheoryAtShape_eq (P i) Q (same i) v).symm
        (originalTheoryAtShape_eq (P j) Q (same j) v).symm raw]
      rw [contextSortForget_cast (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)]
      simp only [cast_cast, cast_eq, sortReadout]
    _ = _ := congrFun originalMap (sortForget i v s)

/-- Prescribed ranks for the actual context index come from the original
Pi ranks and original α correspondence, not from GL invertibility. -/
theorem indexedContextRankMap (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex)
    (s : (theoryAtShape (Cctx i) Q (same i) v).obj.signature.SortType) :
    rankAtShape (Cctx j) Q (same j) v (Theory.sortMap ((CTctx A).map φ v).hom s) =
      rankAtShape (Cctx i) Q (same i) v s := by
  calc
    _ = rankAtShape (P j) Q (same j) v
        (sortForget j v (Theory.sortMap ((CTctx A).map φ v).hom s)) :=
      congrFun (contextRankAtShape (P j) (U j) (trees j) (closed j)
        (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j)
        Q (same j) v) _
    _ = rankAtShape (P j) Q (same j) v (Theory.sortMap (T.theory.map φ v).hom (sortForget i v s)) :=
      congrArg (rankAtShape (P j) Q (same j) v)
        (indexedContextSortMapForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport A φ v s)
    _ = rankAtShape (P i) Q (same i) v (sortForget i v s) := T.rank_map φ v (sortForget i v s)
    _ = _ := (congrFun (contextRankAtShape (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
        Q (same i) v) s).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

local notation "CTctx" => indexedContextOriginalTheoryIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "sortForget" => fun (i : I) (v : Q.Vertex) =>
  contextSortForget (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i)
    (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v

/-- Original sharedSource names construct their actual supported-input name
functor from the original name correspondence and original retention alone. -/
def indexedContextSharedSourceNameFunctor (A : IndexedContextInput P Q same T U) (v : Q.Vertex) : I ⥤ Type u :=
  equivalentNameFunctor
    (retainedNameFunctor (T.sharedSource.toFunctor v)
      (fun i => sharedSourceNamesKept (P i) (U i) Q (same i) v)
      (fun φ p kept => A.sharedSource_names φ v p kept))
    (fun i => SharedSourceNames (Cctx i) Q (same i) v)
    (fun i => (contextSharedSourceNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v).symm)

/-- Forgetting the supported sharedSource name after its actual map reads the
same original declaration-name map, with no new vector/state action. -/
theorem indexedContextSharedSourceNameMap (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex) (p : SharedSourceNames (Cctx i) Q (same i) v) :
    ((contextSharedSourceNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextSharedSourceNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).val =
      T.sharedSource.map φ v ((contextSharedSourceNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val :=
  congrArg Subtype.val ((contextSharedSourceNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v).apply_symm_apply _)

/-- The supported sharedSource declaration index is derived from the original
name functor, original α sort map, and the actual retained-name positions. -/
def indexedContextSharedSourceNameIndex (A : IndexedContextInput P Q same T U) :
    OriginalNameIndex Cctx Q same (CTctx A)
      (fun i v => SharedSourceNames (Cctx i) Q (same i) v)
      (fun i v => sharedSourceSort (Cctx i) Q (same i) v) where
  map φ v := (indexedContextSharedSourceNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ
  map_id i v := (indexedContextSharedSourceNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map_id i
  map_comp φ ψ v := (indexedContextSharedSourceNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map_comp φ ψ
  sort_map {i j} φ v p := by
    apply contextSortForget_injective (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
    calc
      _ = Theory.sortMap (T.theory.map φ v).hom
          (sortForget i v (sharedSourceSort (Cctx i) Q (same i) v p)) :=
        indexedContextSortMapForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v _
      _ = Theory.sortMap (T.theory.map φ v).hom
          (sharedSourceSort (P i) Q (same i) v ((contextSharedSourceNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) :=
        congrArg (Theory.sortMap (T.theory.map φ v).hom)
          (contextSharedSourceSortAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v p)
      _ = sharedSourceSort (P j) Q (same j) v (T.sharedSource.map φ v ((contextSharedSourceNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) :=
        T.sharedSource.sort_map φ v _
      _ = sharedSourceSort (P j) Q (same j) v
          ((contextSharedSourceNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextSharedSourceNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).val :=
        congrArg (sharedSourceSort (P j) Q (same j) v)
          (indexedContextSharedSourceNameMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v p).symm
      _ = _ := (contextSharedSourceSortAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
        ((indexedContextSharedSourceNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).symm

/-- Original sharedTarget names construct their actual supported-input name
functor from the original name correspondence and original retention alone. -/
def indexedContextSharedTargetNameFunctor (A : IndexedContextInput P Q same T U) (v : Q.Vertex) : I ⥤ Type u :=
  equivalentNameFunctor
    (retainedNameFunctor (T.sharedTarget.toFunctor v)
      (fun i => sharedTargetNamesKept (P i) (U i) Q (same i) v)
      (fun φ p kept => A.sharedTarget_names φ v p kept))
    (fun i => SharedTargetNames (Cctx i) Q (same i) v)
    (fun i => (contextSharedTargetNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v).symm)

/-- Forgetting the supported sharedTarget name after its actual map reads the
same original declaration-name map, with no new vector/state action. -/
theorem indexedContextSharedTargetNameMap (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex) (p : SharedTargetNames (Cctx i) Q (same i) v) :
    ((contextSharedTargetNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextSharedTargetNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).val =
      T.sharedTarget.map φ v ((contextSharedTargetNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val :=
  congrArg Subtype.val ((contextSharedTargetNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v).apply_symm_apply _)

/-- The supported sharedTarget declaration index is derived from the original
name functor, original α sort map, and the actual retained-name positions. -/
def indexedContextSharedTargetNameIndex (A : IndexedContextInput P Q same T U) :
    OriginalNameIndex Cctx Q same (CTctx A)
      (fun i v => SharedTargetNames (Cctx i) Q (same i) v)
      (fun i v => sharedTargetSort (Cctx i) Q (same i) v) where
  map φ v := (indexedContextSharedTargetNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ
  map_id i v := (indexedContextSharedTargetNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map_id i
  map_comp φ ψ v := (indexedContextSharedTargetNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map_comp φ ψ
  sort_map {i j} φ v p := by
    apply contextSortForget_injective (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
    calc
      _ = Theory.sortMap (T.theory.map φ v).hom
          (sortForget i v (sharedTargetSort (Cctx i) Q (same i) v p)) :=
        indexedContextSortMapForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v _
      _ = Theory.sortMap (T.theory.map φ v).hom
          (sharedTargetSort (P i) Q (same i) v ((contextSharedTargetNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) :=
        congrArg (Theory.sortMap (T.theory.map φ v).hom)
          (contextSharedTargetSortAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v p)
      _ = sharedTargetSort (P j) Q (same j) v (T.sharedTarget.map φ v ((contextSharedTargetNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) :=
        T.sharedTarget.sort_map φ v _
      _ = sharedTargetSort (P j) Q (same j) v
          ((contextSharedTargetNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextSharedTargetNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).val :=
        congrArg (sharedTargetSort (P j) Q (same j) v)
          (indexedContextSharedTargetNameMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v p).symm
      _ = _ := (contextSharedTargetSortAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
        ((indexedContextSharedTargetNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).symm

/-- Original fixed names construct their actual supported-input name
functor from the original name correspondence and original retention alone. -/
def indexedContextFixedNameFunctor (v : Q.Vertex) : I ⥤ Type u :=
  equivalentNameFunctor
    (T.fixed.toFunctor v)
    (fun i => FixedNames (Cctx i) Q (same i) v)
    (fun i => (contextFixedNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v).symm)

/-- Forgetting the supported fixed name after its actual map reads the
same original declaration-name map, with no new vector/state action. -/
theorem indexedContextFixedNameMap
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex) (p : FixedNames (Cctx i) Q (same i) v) :
    ((contextFixedNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextFixedNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v).map φ p)) =
      T.fixed.map φ v ((contextFixedNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p) :=
  (contextFixedNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v).apply_symm_apply _

/-- The supported fixed declaration index is derived from the original
name functor, original α sort map, and the actual retained-name positions. -/
def indexedContextFixedNameIndex (A : IndexedContextInput P Q same T U) :
    OriginalNameIndex Cctx Q same (CTctx A)
      (fun i v => FixedNames (Cctx i) Q (same i) v)
      (fun i v => fixedSort (Cctx i) Q (same i) v) where
  map φ v := (indexedContextFixedNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v).map φ
  map_id i v := (indexedContextFixedNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v).map_id i
  map_comp φ ψ v := (indexedContextFixedNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v).map_comp φ ψ
  sort_map {i j} φ v p := by
    apply contextSortForget_injective (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
    calc
      _ = Theory.sortMap (T.theory.map φ v).hom
          (sortForget i v (fixedSort (Cctx i) Q (same i) v p)) :=
        indexedContextSortMapForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v _
      _ = Theory.sortMap (T.theory.map φ v).hom
          (fixedSort (P i) Q (same i) v ((contextFixedNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p)) :=
        congrArg (Theory.sortMap (T.theory.map φ v).hom)
          (contextFixedSortAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v p)
      _ = fixedSort (P j) Q (same j) v (T.fixed.map φ v ((contextFixedNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p)) :=
        T.fixed.sort_map φ v _
      _ = fixedSort (P j) Q (same j) v
          ((contextFixedNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextFixedNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v).map φ p)) :=
        congrArg (fixedSort (P j) Q (same j) v)
          (indexedContextFixedNameMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport φ v p).symm
      _ = _ := (contextFixedSortAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
        ((indexedContextFixedNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v).map φ p)).symm

/-- Original parameter names construct their actual supported-input name
functor from the original name correspondence and original retention alone. -/
def indexedContextParameterNameFunctor (A : IndexedContextInput P Q same T U) (v : Q.Vertex) : I ⥤ Type u :=
  equivalentNameFunctor
    (retainedNameFunctor (T.parameter.toFunctor v)
      (fun i => parameterNamesKept (P i) (U i) Q (same i) v)
      (fun φ p kept => A.parameter_names φ v p kept))
    (fun i => ParameterNames (Cctx i) Q (same i) v)
    (fun i => (contextParameterNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v).symm)

/-- Forgetting the supported parameter name after its actual map reads the
same original declaration-name map, with no new vector/state action. -/
theorem indexedContextParameterNameMap (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex) (p : ParameterNames (Cctx i) Q (same i) v) :
    ((contextParameterNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextParameterNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).val =
      T.parameter.map φ v ((contextParameterNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val :=
  congrArg Subtype.val ((contextParameterNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v).apply_symm_apply _)

/-- The supported parameter declaration index is derived from the original
name functor, original α sort map, and the actual retained-name positions. -/
def indexedContextParameterNameIndex (A : IndexedContextInput P Q same T U) :
    OriginalNameIndex Cctx Q same (CTctx A)
      (fun i v => ParameterNames (Cctx i) Q (same i) v)
      (fun i v => parameterSort (Cctx i) Q (same i) v) where
  map φ v := (indexedContextParameterNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ
  map_id i v := (indexedContextParameterNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map_id i
  map_comp φ ψ v := (indexedContextParameterNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map_comp φ ψ
  sort_map {i j} φ v p := by
    apply contextSortForget_injective (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
    calc
      _ = Theory.sortMap (T.theory.map φ v).hom
          (sortForget i v (parameterSort (Cctx i) Q (same i) v p)) :=
        indexedContextSortMapForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v _
      _ = Theory.sortMap (T.theory.map φ v).hom
          (parameterSort (P i) Q (same i) v ((contextParameterNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) :=
        congrArg (Theory.sortMap (T.theory.map φ v).hom)
          (contextParameterSortAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v p)
      _ = parameterSort (P j) Q (same j) v (T.parameter.map φ v ((contextParameterNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) :=
        T.parameter.sort_map φ v _
      _ = parameterSort (P j) Q (same j) v
          ((contextParameterNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextParameterNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).val :=
        congrArg (parameterSort (P j) Q (same j) v)
          (indexedContextParameterNameMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v p).symm
      _ = _ := (contextParameterSortAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
        ((indexedContextParameterNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).symm

/-- The actual supported finite family has its original complete index:
original α and ranks, both shared endpoint name families, every fixed block,
and each retained independent parameter are all constructed from raw input. -/
def indexedContextOriginalDiagramIndex (A : IndexedContextInput P Q same T U) :
    OriginalDiagramIndex Cctx Q same where
  theory := CTctx A
  rank_map := indexedContextRankMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  sharedSource := indexedContextSharedSourceNameIndex P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  sharedTarget := indexedContextSharedTargetNameIndex P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  fixed := indexedContextFixedNameIndex P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  parameter := indexedContextParameterNameIndex P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
