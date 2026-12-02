import Formal.SHIGURE.Part3.SemanticChanges.SelectedSyntaxNames
import Formal.SHIGURE.Part1.ContextSelectedProofs

/-! # Recording selected inference trees under ambient names -/

universe u

namespace SHIGURE.DeclarationContext.Selected

variable {Q : PrimitivePresentation.{u}} {V : DeclarationContext Q}

/-- Selection leaves the de Bruijn position of a retained variable unchanged. -/
theorem selectVar_position {Γ : List Q.signature.SortType}
    (keep : Declaration.sorts Γ ⊆ V.declarations) {s : Q.signature.SortType} (x : Var Γ s) :
    (selectVar keep x).position = x.position := by
  induction x with
  | here => rfl
  | there x ih => exact congrArg Nat.succ (ih _)

/-- List a renaming's target positions in source-variable order. -/
private def positions {T : Theory.{u}} {Δ : List T.signature.SortType} :
    {Γ : List T.signature.SortType} → Renaming Γ Δ → List Nat
  | [], _ => []
  | _ :: _, ρ => (ρ .here).position :: positions (T := T) (fun i => ρ (.there i))

/-- A renaming over retained names has the original ordered position list. -/
private theorem positions_select {Γ Δ : List Q.signature.SortType}
    (source : Declaration.sorts Γ ⊆ V.declarations) (target : Declaration.sorts Δ ⊆ V.declarations)
    (ρ : Renaming Γ Δ) :
    positions (T := theory V) (selectRenaming source target ρ) = positions (T := Q.theory) ρ := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih =>
    exact congrArg₂ List.cons (selectVar_position target (ρ .here))
      (ih ((tailSortsSubset s Γ).trans source) (fun i => ρ (.there i)))

/-- A heterogeneous identification of proofs over equal root sequents gives equal records. -/
private theorem record_heq {T : Theory.{u}} {S : Signature.{u}} {L : Type u}
    (names : SignatureNames T.signature S) (lawName : T.LawName → L)
    {l l' : Law T.signature} (same : l = l')
    {d : Derivation T l.input l.conclusion} {d' : Derivation T l'.input l'.conclusion}
    (identified : HEq d d') : Derivation.record names lawName d = Derivation.record names lawName d' := by
  cases same
  cases eq_of_heq identified
  rfl

/-- Apply heterogeneous record preservation to records with separately written indices. -/
private theorem record_heq_indices {T : Theory.{u}} {S : Signature.{u}} {L : Type u}
    (names : SignatureNames T.signature S) (lawName : T.LawName → L)
    {Γ Δ : List T.signature.SortType} {p q : Formula T.signature Γ} {p' q' : Formula T.signature Δ}
    {d : Derivation T p q} {d' : Derivation T p' q'}
    (roots : (⟨Γ, p, q⟩ : Law T.signature) = ⟨Δ, p', q'⟩) (terms : HEq d d') :
    Derivation.record names lawName d = Derivation.record names lawName d' :=
  record_heq names lawName roots terms

/-- Reading the retained graph rule recovers its tag and its primitive name. -/
private theorem read_selected_rule (r : GraphAxiom Q.signature)
    (kept : Declaration.graphRuleName r ∈ V.declarations) :
    (names V).graphAxiom (selectRule r kept) = (SignatureNames.identity Q.signature).graphAxiom r := by
  cases r with
  | functional op => cases op <;> rfl
  | totality | quantityTotality | graphImpliesDomain | domainImpliesGraph => rfl

/-- Read the root rule and its ordered list of completely recorded premises. -/
private def ruleAndPremises {S : Signature.{u}} {L : Type u} : RecordedDerivation S L →
    ProofRuleData S L × List (RecordedDerivation S L)
  | .node _ rule premises => (rule, premises)

/-- Unary inference rules retain the complete recorded premise. -/
private theorem unaryInference {S : Signature.{u}} {L : Type u} (r : ProofRuleData S L)
    {a b : RecordedDerivation S L} (child : a = b) : (r, [a]) = (r, [b]) := by
  cases child
  rfl

/-- Binary inference rules retain the left and right premise in that order. -/
private theorem binaryInference {S : Signature.{u}} {L : Type u} (r : ProofRuleData S L)
    {a b a' b' : RecordedDerivation S L} (left : a = a') (right : b = b') :
    (r, [a, b]) = (r, [a', b']) := by
  cases left
  cases right
  rfl

/-- Read the variable-position data directly from a renaming node in the public recorder. -/
private def recordedPositions {T : Theory.{u}} {Γ Δ : List T.signature.SortType} (ρ : Renaming Γ Δ) : List Nat :=
  match (ruleAndPremises (Derivation.record (T := T) (SignatureNames.identity T.signature) (fun _ => PUnit.unit)
      (Derivation.rename ρ (.refl .truth)))).1 with
  | .rename ps => ps
  | _ => []

/-- The recorder numbers renaming variables in their original order. -/
private theorem recordedPositions_eq {T : Theory.{u}} {Γ Δ : List T.signature.SortType} (ρ : Renaming Γ Δ) :
    recordedPositions (T := T) ρ = positions (T := T) ρ := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih => exact congrArg (List.cons (ρ .here).position) (ih (fun i => ρ (.there i)))

/-- The payload of a renaming node lists positions in order and retains its unique premise. -/
private theorem rename_payload {T : Theory.{u}} {S : Signature.{u}} {L : Type u}
    (names : SignatureNames T.signature S) (lawName : T.LawName → L)
    {Γ Δ : List T.signature.SortType} {p q : Formula T.signature Γ}
    (ρ : Renaming Γ Δ) (d : Derivation T p q) :
    ruleAndPremises (Derivation.record names lawName (Derivation.rename ρ d)) =
      (.rename (positions (T := T) ρ), [Derivation.record names lawName d]) :=
  congrArg (fun ps => (ProofRuleData.rename ps, [Derivation.record names lawName d])) (recordedPositions_eq (T := T) ρ)

/-- Reconstruct a recorded tree from the written sequent and the root inference. -/
private theorem record_decomposition {T : Theory.{u}} {S : Signature.{u}} {L : Type u}
    (names : SignatureNames T.signature S) (lawName : T.LawName → L)
    {Γ : List T.signature.SortType} {p q : Formula T.signature Γ} (d : Derivation T p q) :
    let inference := ruleAndPremises (Derivation.record names lawName d)
    Derivation.record names lawName d = .node (names.law ⟨Γ, p, q⟩) inference.1 inference.2 := by
  cases d <;> rfl

/-- Identify records by their root sequents, rules, and ordered recorded premises. -/
private theorem sameRecord {T T' : Theory.{u}} {S : Signature.{u}} {L : Type u}
    (names : SignatureNames T.signature S) (lawName : T.LawName → L)
    (names' : SignatureNames T'.signature S) (lawName' : T'.LawName → L)
    {Γ : List T.signature.SortType} {p q : Formula T.signature Γ} (d : Derivation T p q)
    {Γ' : List T'.signature.SortType} {p' q' : Formula T'.signature Γ'} (d' : Derivation T' p' q')
    (statement : names.law ⟨Γ, p, q⟩ = names'.law ⟨Γ', p', q'⟩)
    (inference : ruleAndPremises (Derivation.record names lawName d) =
      ruleAndPremises (Derivation.record names' lawName' d')) :
    Derivation.record names lawName d = Derivation.record names' lawName' d' :=
  (record_decomposition names lawName d).trans
    ((congrArg₂ (fun l (i : ProofRuleData S L × List (RecordedDerivation S L)) =>
      RecordedDerivation.node l i.1 i.2) statement inference).trans
      (record_decomposition names' lawName' d').symm)

/-- The graph-leaf transport identifies the selected rule's actual structural sequent. -/
private theorem graphInference (r : GraphAxiom Q.signature)
    (kept : Declaration.derivation (Derivation.graph (T := Q.theory) r) ⊆ V.declarations) :
    ruleAndPremises (Derivation.record (T := theory V) (names V) (fun n => n.val.val)
      (selectDerivation (.graph r) kept)) =
    ruleAndPremises (Derivation.record (T := Q.theory) (SignatureNames.identity Q.signature)
      Subtype.val (.graph r)) := by
  let d := Derivation.graph (T := Q.theory) r
  let present := kept (derivation_root d (Declaration.graphRuleName_mem_lawBody r))
  let raw := Derivation.graph (T := theory V) (selectRule r present)
  have identified : HEq (selectDerivation d kept) raw := by
    exact cast_heq _ _
  have same := record_heq (names V) (fun n : (theory V).LawName => n.val.val)
    (selectRule_toLaw r present) identified
  rw [same]
  exact congrArg (fun r => (ProofRuleData.graph r, [])) (read_selected_rule r present)

/-- A selected renaming node keeps the original ordered position list and its unique premise. -/
private theorem renameInference {Γ Δ : List Q.signature.SortType} {p q : Formula Q.signature Γ}
    (ρ : Renaming Γ Δ) (prior : Derivation Q.theory p q)
    (kept : Declaration.derivation (Derivation.rename ρ prior) ⊆ V.declarations)
    (ih : ∀ sub : Declaration.derivation prior ⊆ V.declarations,
      Derivation.record (T := theory V) (names V) (fun n => n.val.val) (selectDerivation prior sub) =
      Derivation.record (T := Q.theory) (SignatureNames.identity Q.signature) Subtype.val prior) :
    ruleAndPremises (Derivation.record (T := theory V) (names V) (fun n => n.val.val)
      (selectDerivation (Derivation.rename ρ prior) kept)) =
    ruleAndPremises (Derivation.record (T := Q.theory) (SignatureNames.identity Q.signature)
      Subtype.val (Derivation.rename ρ prior)) := by
  let d := Derivation.rename ρ prior
  let sub := (Declaration.derivationOf_rename rfl Subtype.val ρ prior).trans kept
  let source := (Declaration.sorts_subset_formulaSupport p).trans (derivation_input prior sub)
  let target := (Declaration.sorts_subset_formulaSupport (p.rename ρ)).trans (derivation_input d kept)
  let selected : Renaming (context Γ source) (context Δ target) := selectRenaming source target ρ
  let raw := Derivation.rename (T := theory V) selected (selectDerivation prior sub)
  let lhs := selectFormula_rename p ρ (derivation_input prior sub) (derivation_input d kept)
  let rhs := selectFormula_rename q ρ (derivation_result prior sub) (derivation_result d kept)
  have roots := congrArg₂ (Law.mk (sig := signature V) (context Δ target)) lhs rhs
  have identified : HEq (selectDerivation d kept) raw := by
    first | rfl | exact cast_heq _ _ | exact (cast_heq _ _).trans (cast_heq _ _)
  have same := record_heq (names V) (fun n : (theory V).LawName => n.val.val) roots identified
  rw [same, rename_payload, rename_payload, positions_select, ih sub]

/-- Existential introduction records the same chosen free variable position. -/
private theorem existsIntroInference {Γ : List Q.signature.SortType} {s : Q.signature.SortType}
    (p : Formula Q.signature (s :: Γ)) (x : Var Γ s)
    (kept : Declaration.derivation (Derivation.existsIntro (T := Q.theory) p x) ⊆ V.declarations) :
    ruleAndPremises (Derivation.record (T := theory V) (names V) (fun n => n.val.val)
      (selectDerivation (.existsIntro p x) kept)) =
    ruleAndPremises (Derivation.record (T := Q.theory) (SignatureNames.identity Q.signature)
      Subtype.val (.existsIntro p x)) := by
  let d := Derivation.existsIntro (T := Q.theory) p x
  let input := derivation_input d kept
  let output := derivation_result d kept
  let body := existsSupport output
  let free := (Declaration.sorts_subset_formulaSupport _).trans input
  let bodyContext := context_cons s Γ ((Declaration.sorts_subset_formulaSupport p).trans body)
  let p' := cast (congrArg (Formula (signature V)) bodyContext) (selectFormula p body)
  let raw := Derivation.existsIntro (T := theory V) p' (selectVar free x)
  have roots := congrArg₂ (Law.mk (sig := signature V) (context Γ free))
    (selectFormula_openHead_cast p x body input) (selectFormula_ex_cast p output)
  have identified : HEq (selectDerivation d kept) raw := by
    exact cast_heq _ _
  have same := record_heq (names V) (fun n : (theory V).LawName => n.val.val) roots identified
  rw [same]
  exact congrArg (fun n => (ProofRuleData.existsIntro n, [])) (selectVar_position free x)

/-- Reindexing the unique premise of existential elimination preserves its whole derivation. -/
private theorem existsElimInference {Γ : List Q.signature.SortType} {s : Q.signature.SortType}
    {p : Formula Q.signature (s :: Γ)} {c q : Formula Q.signature Γ}
    (child : Derivation Q.theory ((c.rename (fun i => Var.there i)).conj p) (q.rename (fun i => Var.there i)))
    (kept : Declaration.derivation (Derivation.existsElim (T := Q.theory) (Γ := Γ) (s := s) (p := p) (c := c) (q := q) child) ⊆ V.declarations)
    (ih : ∀ sub : Declaration.derivation child ⊆ V.declarations,
      Derivation.record (T := theory V) (names V) (fun n => n.val.val) (selectDerivation child sub) =
      Derivation.record (T := Q.theory) (SignatureNames.identity Q.signature) Subtype.val child) :
    ruleAndPremises (Derivation.record (T := theory V) (names V) (fun n => n.val.val)
      (selectDerivation (Derivation.existsElim (T := Q.theory) (Γ := Γ) (s := s) (p := p) (c := c) (q := q) child) kept)) =
    ruleAndPremises (Derivation.record (T := Q.theory) (SignatureNames.identity Q.signature)
      Subtype.val (Derivation.existsElim (T := Q.theory) (Γ := Γ) (s := s) (p := p) (c := c) (q := q) child)) := by
  let d := Derivation.existsElim (T := Q.theory) (Γ := Γ) (s := s) (p := p) (c := c) (q := q) child
  let sub := (Declaration.derivationOf_existsElim (T := Q.theory) (p := p) (c := c) (q := q) rfl Subtype.val child).trans kept
  let outer := (Declaration.binarySupport_left (Declaration.formula_conj c p.ex)).trans (derivation_input d kept)
  let inner := (Declaration.binarySupport_left (Declaration.formula_conj
    (c.rename (fun i => Var.there i)) p)).trans (derivation_input child sub)
  let body := (Declaration.binarySupport_right (Declaration.formula_conj
    (c.rename (fun i => Var.there i)) p)).trans (derivation_input child sub)
  apply unaryInference
  refine Eq.trans ?_ (ih sub)
  apply record_heq_indices
  · exact congrArg₂ (Law.mk (sig := signature V) _)
      (congrArg (fun a => a.conj (selectFormula p body)) (selectFormula_there_cast c outer inner).symm)
      (selectFormula_there_cast q (derivation_result d kept) (derivation_result child sub)).symm
  · exact (cast_heq _ _).trans (cast_heq _ _)

/-- The substitution rule retains the uninstantiated formula carried by its record. -/
private theorem substitutionPatternSupported {Γ : List Q.signature.SortType} {s : Q.signature.SortType}
    (body : Formula Q.signature (s :: Γ)) (x y : Var Γ s)
    (kept : Declaration.derivation (Derivation.eqSubst (T := Q.theory) body x y) ⊆ V.declarations) :
    Declaration.lawBody (P := Q) ⟨s :: Γ, .truth, body⟩ ⊆ V.declarations := by
  let output := derivation_result _ kept
  let free := (Declaration.sorts_subset_formulaSupport (body.rename (Renaming.openHead y))).trans output
  have written : Declaration.formula body ⊆ Declaration.formulaSupport (P := Q) (body.rename (Renaming.openHead y)) := by
    rw [Declaration.formulaSupport_eq, Declaration.formula_rename]
    exact Set.subset_union_right
  simp only [Declaration.lawBody_eq, Declaration.formula_truth, Set.union_empty]
  exact Set.union_subset (Declaration.sorts_cons_subset (varKept free y) free) (written.trans output)

/-- Reading the selected substitution pattern retains its whole bound context and formula. -/
private theorem substitutionPatternRecord {Γ : List Q.signature.SortType} {s : Q.signature.SortType}
    (p : Formula Q.signature (s :: Γ)) (keep : Declaration.lawBody (P := Q) ⟨s :: Γ, .truth, p⟩ ⊆ V.declarations) :
    (names V).law ⟨_, .truth, selectFormula p
      ((Declaration.formulaSupport_conclusion_subset_lawBody (P := Q) ⟨s :: Γ, .truth, p⟩).trans keep)⟩ =
      (SignatureNames.identity Q.signature).law ⟨s :: Γ, .truth, p⟩ :=
  names_selectLaw _ keep

/-- Equality substitution keeps the uninstantiated formula and both variable positions. -/
private theorem eqSubstInference {Γ : List Q.signature.SortType} {s : Q.signature.SortType}
    (p : Formula Q.signature (s :: Γ)) (x y : Var Γ s)
    (kept : Declaration.derivation (Derivation.eqSubst (T := Q.theory) p x y) ⊆ V.declarations) :
    ruleAndPremises (Derivation.record (T := theory V) (names V) (fun n => n.val.val)
      (selectDerivation (.eqSubst p x y) kept)) =
    ruleAndPremises (Derivation.record (T := Q.theory) (SignatureNames.identity Q.signature)
      Subtype.val (.eqSubst p x y)) := by
  let d := Derivation.eqSubst (T := Q.theory) p x y
  let input := derivation_input d kept
  let output := derivation_result d kept
  let support := substitutionPatternSupported p x y kept
  let body := (Declaration.formulaSupport_conclusion_subset_lawBody (P := Q) ⟨s :: Γ, .truth, p⟩).trans support
  let free := (Declaration.sorts_subset_formulaSupport _).trans output
  let p' := cast (congrArg (Formula (signature V)) (context_cons s Γ
    ((Declaration.sorts_subset_formulaSupport p).trans body))) (selectFormula p body)
  let raw := Derivation.eqSubst (T := theory V) p' (selectVar free x) (selectVar free y)
  let left := Formula.atom (Atomic.eq x y)
  let opened := (Declaration.binarySupport_right (Declaration.formula_conj left
    (p.rename (Renaming.openHead x)))).trans input
  let atom : Formula (signature V) (context Γ free) := Formula.atom (Atomic.eq (selectVar free x) (selectVar free y))
  have roots := congrArg₂ (Law.mk (sig := signature V) (context Γ free))
    (congrArg (Formula.conj atom) (selectFormula_openHead_cast p x body opened))
    (selectFormula_openHead_cast p y body output)
  have identified : HEq (selectDerivation d kept) raw := by
    first | rfl | exact cast_heq _ _ | exact (cast_heq _ _).trans (cast_heq _ _)
  have same := record_heq (names V) (fun n : (theory V).LawName => n.val.val) roots identified
  rw [same]
  change (ProofRuleData.eqSubst _ (selectVar free x).position (selectVar free y).position, []) = _
  rw [selectVar_position, selectVar_position]
  exact congrArg (fun l => (ProofRuleData.eqSubst l x.position y.position, []))
    (substitutionPatternRecord p support)

/-- The ambient root is the same written Law at every step of the induction. -/
private theorem selectedRecordFromInference {Γ : List Q.theory.signature.SortType}
    {p q : Formula Q.theory.signature Γ} (d : Derivation Q.theory p q)
    (kept : Declaration.derivation d ⊆ V.declarations)
    (inference : ruleAndPremises (Derivation.record (T := theory V) (names V) (fun n => n.val.val)
      (selectDerivation d kept)) = ruleAndPremises
      (Derivation.record (T := Q.theory) (SignatureNames.identity Q.signature) Subtype.val d)) :
    Derivation.record (T := theory V) (names V) (fun n => n.val.val) (selectDerivation d kept) =
    Derivation.record (T := Q.theory) (SignatureNames.identity Q.signature) Subtype.val d :=
  sameRecord _ _ _ _ _ _ (names_selectLaw _ ((derivation_root d).trans kept)) inference

/-- Selecting a derivation preserves every ambient sequent, rule name, and ordered premise. -/
theorem record_selectDerivation (V : DeclarationContext Q) {Γ : List Q.theory.signature.SortType}
    {p q : Formula Q.theory.signature Γ} (d : Derivation Q.theory p q)
    (kept : Declaration.derivation d ⊆ V.declarations) :
    Derivation.record (T := theory V) (names V) (fun n => n.val.val) (selectDerivation d kept) =
    Derivation.record (T := Q.theory) (SignatureNames.identity Q.signature) Subtype.val d := by
  let claim {Γ : List Q.theory.signature.SortType} (p q : Formula Q.theory.signature Γ)
      (proof : Derivation Q.theory p q) := ∀ keep : Declaration.derivation proof ⊆ V.declarations,
    Derivation.record (T := theory V) (names V) (fun n => n.val.val) (selectDerivation proof keep) =
    Derivation.record (T := Q.theory) (SignatureNames.identity Q.signature) Subtype.val proof
  refine Derivation.rec (T := Q.theory) (motive := @claim)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ d kept
  all_goals
    intros
    dsimp only [claim] at *
    intro kept
    apply selectedRecordFromInference
    first
    | rfl
    | exact graphInference _ kept
    | apply renameInference <;> assumption
    | apply existsElimInference <;> assumption
    | exact existsIntroInference _ _ kept
    | exact eqSubstInference _ _ _ kept
    | apply binaryInference <;> apply_assumption

end SHIGURE.DeclarationContext.Selected
