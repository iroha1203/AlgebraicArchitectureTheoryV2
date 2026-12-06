import Formal.SHIGURE.Part3.ConstrainedChanges.OpenRuleExpressions

/-! # Genuine substitutions between different primitive rule shapes

Definition 8.5 substitutes actual polynomial expressions when translating
typed generators. A source rule may be sent to a target tree with different
symbols and internal arities. Only the original source input positions are
used as typed placeholders. This extends the existing same-symbol RuleMap
without identifying different RuleShape values.

## Implementation notes

The substitution data consists of a type map and actual open target trees.
Its separate primitive soundness predicate reads original rule domains and
open-tree evaluation. Whole expression and candidate soundness are derived
by induction; no normal-form or equivalence conclusion is an input field.
-/

universe u v u' v' u'' v'' w

noncomputable section

namespace SHIGURE.ConstrainedChanges

variable {S : RuleShape.{u}} {S' : RuleShape.{u'}}
  (R : RuleData.{u,v} S) (R' : RuleData.{u',v'} S')

/-- A typed primitive generator is replaced by a genuine target expression
in its original finite input positions; the target shape can be different. -/
structure RuleExpressionSubstitution where
  onType : S.TypeName → S'.TypeName
  rule (r : S.Rule) (p : R.Parameter r) :
    OpenRuleExpr R' (fun j : Fin (S.arity r) => onType (S.inputType r j))
      (onType (S.resultType r))

variable {R R'}

/-- Substitute target trees recursively into an actual closed RuleExpr. -/
def RuleExpressionSubstitution.expression (F : RuleExpressionSubstitution R R') :
    {i : S.TypeName} → RuleExpr R i → RuleExpr R' (F.onType i)
  | _, .app r p children =>
      (F.rule r p).instantiate (fun j => F.expression (children j))

/-- Translate an open tree using the same actual primitive substitution;
its original placeholders retain their positions under the type map. -/
def OpenRuleExpr.translate (F : RuleExpressionSubstitution R R')
    {ι : Type w} {Γ : ι → S.TypeName} :
    {i : S.TypeName} → OpenRuleExpr R Γ i → OpenRuleExpr R' (F.onType ∘ Γ) (F.onType i)
  | _, .var j => .var j
  | _, .app r p children =>
      (F.rule r p).substitute (fun j => (children j).translate F)

/-- Primitive soundness tests each original defined rule application
against its actual replacement tree. It does not assume any statement
about whole candidates, comparison words or completeness. -/
def RuleExpressionSubstitutionSound (F : RuleExpressionSubstitution R R')
    (onData : (i : S.TypeName) → R.Data i → R'.Data (F.onType i)) : Prop :=
  ∀ (r : S.Rule) (p : R.Parameter r)
    (values : (j : Fin (S.arity r)) → R.Data (S.inputType r j))
    (defined : (p, values) ∈ R.domain r),
    OpenRuleEvaluates (fun j => onData _ (values j)) (F.rule r p)
      (onData _ (R.interpret r ⟨(p, values), defined⟩))

/-- Actual closed-expression evaluation is preserved by the primitive
substitution's open evaluation equations. -/
theorem RuleExpressionSubstitution.expression_evaluates
    (F : RuleExpressionSubstitution R R')
    (onData : (i : S.TypeName) → R.Data i → R'.Data (F.onType i))
    (sound : RuleExpressionSubstitutionSound F onData)
    {i : S.TypeName} {e : RuleExpr R i} {x : R.Data i} (evaluated : RuleEvaluates e x) :
    RuleEvaluates (F.expression e) (onData i x) := by
  induction evaluated with
  | app r p children values evaluated defined ih =>
      exact (sound r p values defined).instantiate (fun j => F.expression (children j)) ih

/-- The same substitution preserves evaluated open trees with the
original typed input values, even when generator arities change. -/
theorem OpenRuleEvaluates.translate
    (F : RuleExpressionSubstitution R R')
    (onData : (i : S.TypeName) → R.Data i → R'.Data (F.onType i))
    (sound : RuleExpressionSubstitutionSound F onData)
    {ι : Type w} {Γ : ι → S.TypeName} {inputs : (j : ι) → R.Data (Γ j)}
    {i : S.TypeName} {e : OpenRuleExpr R Γ i} {x : R.Data i}
    (evaluated : OpenRuleEvaluates inputs e x) :
    OpenRuleEvaluates (fun j => onData _ (inputs j)) (e.translate F) (onData i x) := by
  induction evaluated with
  | var j => exact OpenRuleEvaluates.var j
  | app r p children values evaluated defined ih =>
      exact (sound r p values defined).substitute
        (fun j => (children j).translate F) (fun j => onData _ (inputs j)) ih

/-- Defined candidates are mapped to actual defined candidates, with
definedness generated from the primitive substitution soundness proof. -/
def RuleExpressionSubstitution.candidate
    (F : RuleExpressionSubstitution R R')
    (onData : (i : S.TypeName) → R.Data i → R'.Data (F.onType i))
    (sound : RuleExpressionSubstitutionSound F onData)
    {i : S.TypeName} (e : RuleCandidate R i) : RuleCandidate R' (F.onType i) :=
  ⟨F.expression e.val, ⟨onData i e.eval,
    F.expression_evaluates onData sound e.evaluates⟩⟩

/-- Evaluation after genuine expression substitution is the original
data action, with no new choice of an evaluation witness. -/
theorem RuleExpressionSubstitution.eval_candidate
    (F : RuleExpressionSubstitution R R')
    (onData : (i : S.TypeName) → R.Data i → R'.Data (F.onType i))
    (sound : RuleExpressionSubstitutionSound F onData)
    {i : S.TypeName} (e : RuleCandidate R i) :
    (F.candidate onData sound e).eval = onData i e.eval :=
  (RuleCandidate.eval_eq_iff _ _).2 (F.expression_evaluates onData sound e.evaluates)

/-- Identity replaces each primitive generator by that same actual
application to its original typed placeholders. -/
def RuleExpressionSubstitution.refl (R : RuleData.{u,v} S) : RuleExpressionSubstitution R R where
  onType := id
  rule r p := .app r p (fun j => .var j)

/-- The identity substitution is sound for every original defined rule,
including the nullary ones. -/
theorem RuleExpressionSubstitution.refl_sound (R : RuleData.{u,v} S) :
    RuleExpressionSubstitutionSound (RuleExpressionSubstitution.refl R) (fun _ x => x) := by
  intro r p values defined
  exact OpenRuleEvaluates.app r p (fun j => .var j) values
    (fun j => OpenRuleEvaluates.var j) defined

/-- Identity substitution retains the whole original closed syntax tree. -/
theorem RuleExpressionSubstitution.expression_refl {i : S.TypeName} (e : RuleExpr R i) :
    (RuleExpressionSubstitution.refl R).expression e = e := by
  induction e with
  | app r p children ih => exact congrArg (RuleExpr.app r p) (funext ih)

/-- Closed instantiation commutes with actual target-tree translation.
This is the substitution law needed when the target shape changes. -/
theorem OpenRuleExpr.translate_instantiate
    (F : RuleExpressionSubstitution R R') {ι : Type w} {Γ : ι → S.TypeName}
    (arguments : (j : ι) → RuleExpr R (Γ j))
    {i : S.TypeName} (e : OpenRuleExpr R Γ i) :
    F.expression (e.instantiate arguments) =
      (e.translate F).instantiate (fun j => F.expression (arguments j)) := by
  induction e with
  | var j => rfl
  | app r p children ih =>
      change (F.rule r p).instantiate
          (fun j => F.expression ((children j).instantiate arguments)) =
        ((F.rule r p).substitute (fun j => (children j).translate F)).instantiate
          (fun j => F.expression (arguments j))
      rw [OpenRuleExpr.instantiate_substitute]
      exact congrArg (fun args => (F.rule r p).instantiate args) (funext ih)

variable {S'' : RuleShape.{u''}} {R'' : RuleData.{u'',v''} S''}

/-- Compose primitive substitutions by actual open-tree translation,
allowing all three rule shapes and arities to differ. -/
def RuleExpressionSubstitution.comp (G : RuleExpressionSubstitution R' R'')
    (F : RuleExpressionSubstitution R R') : RuleExpressionSubstitution R R'' where
  onType := G.onType ∘ F.onType
  rule r p := (F.rule r p).translate G

/-- Composite primitive soundness is generated by evaluated open-tree
translation, rather than assumed as whole-expression compatibility. -/
theorem RuleExpressionSubstitution.comp_sound
    (G : RuleExpressionSubstitution R' R'') (F : RuleExpressionSubstitution R R')
    (onF : (i : S.TypeName) → R.Data i → R'.Data (F.onType i))
    (onG : (i : S'.TypeName) → R'.Data i → R''.Data (G.onType i))
    (soundF : RuleExpressionSubstitutionSound F onF)
    (soundG : RuleExpressionSubstitutionSound G onG) :
    RuleExpressionSubstitutionSound (G.comp F) (fun i x => onG _ (onF i x)) := by
  intro r p values defined
  exact (soundF r p values defined).translate G onG soundG

/-- Genuine composition retains the exact closed expression produced by
successively performing both substitutions. -/
theorem RuleExpressionSubstitution.expression_comp
    (G : RuleExpressionSubstitution R' R'') (F : RuleExpressionSubstitution R R')
    {i : S.TypeName} (e : RuleExpr R i) :
    (G.comp F).expression e = G.expression (F.expression e) := by
  induction e with
  | app r p children ih =>
      change ((F.rule r p).translate G).instantiate
          (fun j => (G.comp F).expression (children j)) =
        G.expression ((F.rule r p).instantiate (fun j => F.expression (children j)))
      exact (congrArg (fun args => ((F.rule r p).translate G).instantiate args) (funext ih)).trans
        (OpenRuleExpr.translate_instantiate G (fun j => F.expression (children j)) (F.rule r p)).symm

end SHIGURE.ConstrainedChanges
