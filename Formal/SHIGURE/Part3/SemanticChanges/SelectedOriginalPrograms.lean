import Formal.SHIGURE.Part3.SemanticChanges.OriginalProgramAlgebra
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPrimitiveReadout
import Formal.SHIGURE.Part3.SemanticChanges.SourceInputFrames

/-!
# Reading the selected representative on its actual source profiles

Setting 7.1 chooses one interpretation rule at each target model and a source
input correspondence for each used profile. The original term or formula at a
declaration determines the computation. The formation evidence contains only
the fact that its observation is available.
-/

open CategoryTheory

universe u v w t₀ t₁ h d cv cp ch cl cx

namespace SHIGURE.SemanticChanges.CanonicalPrimitive.SelectedOriginal

open ProgramTerm

variable {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁}

section Profile

variable {S T : Signature.{u}}
variable {r₀ : StructureRule.{u,v,w,t₀,h,d} S C O₀} {r₁ : StructureRule.{u,v,w,t₁,h,d} T C O₁}
variable (σ : S.SortType → T.SortType) (B : O₁) (frame : primitiveRuleFrame r₁ = primitiveRuleFrame r₀)
variable (A : OriginalProgram.Algebra.{u,v,w,t₁,h,d,cv,cp,ch,cl,cx} r₁ B)

/-- The actual input correspondence in this mode at the specified sort map and source word. -/
abbrev SourceContext (Γ : List S.SortType) :=
  A.Context (Γ.map σ) ((PrimitiveRuleFrame.castFunctor frame.symm).obj
    ((r₀.input Γ).obj (r₁.carrier B ∘ σ))) (sourceWord frame σ B Γ) inferInstance

/-- The mode may supply a correspondence at this profile. Selecting one is independent
of the original expression and of the interpretation representative at the given sort map. -/
abbrev Contexts := (Γ : List S.SortType) → Option (SourceContext σ B frame A Γ)

variable {σ B frame A} (ctx : Contexts σ B frame A)

/-- Read an original term on the actual input of the source declaration. -/
def term {Γ : List S.SortType} {s : S.SortType} (t : Term T (Γ.map σ) (σ s)) :
    Option (StageValue ((r₀.input Γ).obj (r₁.carrier B ∘ σ)) (r₀.view.obj (r₁.carrier B (σ s)))) :=
  match ctx Γ with
  | none => none
  | some c => (A.readTerm c t).map (PrimitiveRuleFrame.returnStageValue frame _ _)

/-- Read the original predicate on the same shared source input. -/
def formula {Γ : List S.SortType} (φ : Formula T (Γ.map σ)) :
    Option (Sieve ((r₀.input Γ).obj (r₁.carrier B ∘ σ))) :=
  match ctx Γ with
  | none => none
  | some c => (A.readFormula c φ).map (PrimitiveRuleFrame.returnSieve frame _)

end Profile

variable {S T : Theory.{u}}
variable {r₀ : StructureRule.{u,v,w,t₀,h,d} S.signature C O₀} {r₁ : StructureRule.{u,v,w,t₁,h,d} T.signature C O₁}
variable (i : Interpretation S T) {B : O₁} {frame : primitiveRuleFrame r₁ = primitiveRuleFrame r₀}
variable {A : OriginalProgram.Algebra.{u,v,w,t₁,h,d,cv,cp,ch,cl,cx} r₁ B} (ctx : Contexts i.onSort B frame A)

/-- The selected term at an operation, with the source signature fixing both its types. -/
def operation (op : Operation S.signature) :=
  term ctx (Γ := op.arity.inputs) (s := op.arity.output) (i.translation.operation op)

/-- The translation of the named source relation. -/
def relation (j : S.signature.Rel) :=
  formula ctx (Γ := S.signature.relInputs j) (i.translation.relation j)

/-- The translation of the designated source guard. -/
def guard (p : S.signature.Partial) :=
  formula ctx (Γ := (S.signature.partialArity p).inputs) (i.translation.partialDomain p)

/-- The five original roots are available. No value, graph or mono is selected here. -/
structure Formed : Prop where
  total (f : S.signature.Total) :
    (operation i ctx (.total f)).isSome
  quantity (q : S.signature.Quantity) :
    (operation i ctx (.quantity q)).isSome
  relation (j : S.signature.Rel) :
    (SelectedOriginal.relation i ctx j).isSome
  guard (p : S.signature.Partial) :
    (SelectedOriginal.guard i ctx p).isSome
  partialOp (p : S.signature.Partial) :
    (operation i ctx (.partialOp p)).isSome

namespace Formed

variable {i ctx} (ok : Formed i ctx)

/-- Extract the actual original computations from the five observations. -/
def stages : PrimitiveStageData r₀ (r₁.carrier B ∘ i.onSort) where
  total f := (operation i ctx (.total f)).get (ok.total f)
  quantity q := (operation i ctx (.quantity q)).get (ok.quantity q)
  relation j := (SelectedOriginal.relation i ctx j).get (ok.relation j)
  guard p := (SelectedOriginal.guard i ctx p).get (ok.guard p)
  partialOp p := (operation i ctx (.partialOp p)).get (ok.partialOp p)

/-- All five selected stage families are the values returned by their original observations. -/
theorem reads :
    (∀ f, operation i ctx (.total f) = some (ok.stages.total f)) ∧
    (∀ j, SelectedOriginal.relation i ctx j = some (ok.stages.relation j)) ∧
    (∀ p, SelectedOriginal.guard i ctx p = some (ok.stages.guard p)) ∧
    (∀ p, operation i ctx (.partialOp p) = some (ok.stages.partialOp p)) ∧
    (∀ q, operation i ctx (.quantity q) = some (ok.stages.quantity q)) :=
  ⟨fun f => (Option.some_get (ok.total f)).symm, fun j => (Option.some_get (ok.relation j)).symm,
    fun p => (Option.some_get (ok.guard p)).symm, fun p => (Option.some_get (ok.partialOp p)).symm,
    fun q => (Option.some_get (ok.quantity q)).symm⟩

end Formed

end SHIGURE.SemanticChanges.CanonicalPrimitive.SelectedOriginal
