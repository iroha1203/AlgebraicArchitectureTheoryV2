import Formal.SHIGURE.Part3.SemanticChanges.IntrinsicStructuralWires
import Formal.SHIGURE.Part3.SemanticChanges.StageValueSemantics

/-!
# Evaluating written operands on separate tensor blocks

In Construction 7.5 a tensor operand uses one factor for each of its literal
variable occurrences. To apply an operation we first tensor the computations
on their disjoint blocks, then pass their outputs to its actual input. Routing
from the original variables happens once, before any primitive is evaluated.
An interpreted input can be a quotient of its word. Only the resulting arrow
on the used word needs to factor through that quotient.
-/

open CategoryTheory
open scoped MonoidalCategory

universe u v w t h d hp dp

namespace SHIGURE.SemanticChanges.CanonicalPrimitive.Intrinsic

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable {r : StructureRule.{u,v,w,t,h,d} S C O} {B : O}
variable (F : Structure.{u,v,w,t,h,d,hp,dp} r B)
variable {Γ Δ : List S.SortType}

/-- Identity at the literal positions, including at a repeated sort. -/
private def allPositions (Γ : List S.SortType) : Assignment (Var Γ) Γ := ⟨fun i => i⟩

/-- The structural convention chooses its routing once per ordered list of original
occurrences. The identity list uses the identity, and every other choice is generated
by licensed structural maps that read precisely the requested positions. -/
noncomputable def routeWord (ρ : Renaming Δ Γ) : Option (Word r B Γ ⟶ Word r B Δ) := by
  classical
  let positions : Assignment (Var Γ) Δ := ⟨@ρ⟩
  if e : (⟨Δ, positions⟩ : Σ Λ, Assignment (Var Γ) Λ) = ⟨Γ, allPositions Γ⟩ then
    exact some (eqToHom (congrArg (Word r B) (congrArg Sigma.fst e).symm))
  else
    if hc : ∃ p : Circuit F Γ Δ, ∀ {s} (i : Var Δ s), p.positions i = ρ i then
      exact some (Classical.choose hc).map
    else
      exact none

/-- The identity routing on any actual profile reads the original word unchanged. -/
theorem routeWord_identity (Γ : List S.SortType) :
    routeWord F (fun {s} (i : Var Γ s) => i) = some (𝟙 (Word r B Γ)) := by
  classical
  simp [routeWord, allPositions]

private def variablePosition {s : S.SortType} : Term S Γ s → Option (Var Γ s)
  | .var i => some i
  | .app .. => none
  | .letBind .. => none

/-- Read a whole tuple of variables from the written syntax in declaration order. -/
private def variablePositions : (Δ : List S.SortType) → Assignment (Term S Γ) Δ →
    Option (Assignment (Var Γ) Δ)
  | [], _ => some .empty
  | _ :: Δ, ts => do
      let i ← variablePosition ts.head
      let rest ← variablePositions Δ ts.tail
      return .cons i rest

private theorem variablePositions_vars (ρ : Assignment (Var Γ) Δ) :
    variablePositions Δ (⟨fun i => .var (ρ i)⟩ : Assignment (Term S Γ) Δ) = some ρ := by
  induction Δ with
  | nil => exact congrArg some (Assignment.eq_empty ρ).symm
  | cons s Δ ih =>
    change (do
      let i ← some (ρ.head)
      let rest ← variablePositions Δ ⟨fun j => .var (ρ.tail j)⟩
      return Assignment.cons i rest) = some ρ
    rw [ih ρ.tail]
    exact congrArg some (Assignment.cons_head_tail ρ)

/-- A compiled subtree consumes its own ordered occurrences and records where each
occurrence came from in the original context. -/
private structure OperandBlock (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O)
    (Γ : List S.SortType) (Y : r.Ambient) where
  inputs : List S.SortType
  occurrences : Assignment (Var Γ) inputs
  compute : Word r B inputs ⟶ Y

/-- Tensor the head's computation with the tail's computation after splitting their
concatenated occurrence blocks at the original list cut. -/
private noncomputable def tensorBlocks {s : S.SortType}
    (head : OperandBlock r B Γ (SortObject r B s))
    (tail : OperandBlock r B Γ (Word r B Δ)) : OperandBlock r B Γ (Word r B (s :: Δ)) := by
  letI := r.monoidal
  exact ⟨head.inputs ++ tail.inputs, head.occurrences.append tail.occurrences,
    (splitWord r B head.inputs tail.inputs).hom ≫ (head.compute ⊗ₘ tail.compute)⟩

private noncomputable def packBlocks : (Δ : List S.SortType) →
    (∀ {s}, Var Δ s → Option (OperandBlock r B Γ (SortObject r B s))) →
    Option (OperandBlock r B Γ (Word r B Δ))
  | [], _ => some ⟨[], .empty, 𝟙 _⟩
  | _ :: Δ, children => do
      let head ← children .here
      let tail ← packBlocks Δ (fun i => children (.there i))
      return tensorBlocks head tail

/-- The whole variable tuple already is the argument word. For other tuples the
operand values are formed by tensoring exactly their own computations. -/
private noncomputable def operandBlocks (ts : Assignment (Term S Γ) Δ)
    (children : ∀ {s}, Var Δ s → Option (OperandBlock r B Γ (SortObject r B s))) :
    Option (OperandBlock r B Γ (Word r B Δ)) :=
  match variablePositions Δ ts with
  | some ρ => some ⟨Δ, ρ, 𝟙 _⟩
  | none => packBlocks Δ children

/-- An internal linear application uses the primitive on its full, actual input.
A partial primitive is available to the outer stage-graph application. -/
private def totalOperation : (op : Operation S) →
    Option (Input r B op.arity.inputs ⟶ SortObject r B op.arity.output)
  | .total f => some (r.total B f)
  | .quantity q => some (r.quantity B q)
  | .partialOp _ => none

private noncomputable def termBlock : {Γ : List S.SortType} → {s : S.SortType} → Term S Γ s →
    Option (OperandBlock r B Γ (SortObject r B s))
  | _, s, .var i => some ⟨[s], .cons i .empty,
      orderedInputPresentation r [s] (r.carrier B) ≫ (r.unaryIso s).hom.app (r.carrier B)⟩
  | _, _, .app op args =>
      match totalOperation (r := r) (B := B) op with
      | none => none
      | some f => do
          let block ← operandBlocks ⟨@args⟩ (fun i => termBlock (args i))
          return ⟨block.inputs, block.occurrences, block.compute ≫
            orderedInputPresentation r op.arity.inputs (r.carrier B) ≫ f⟩
  | _, _, .letBind .. => none

/-- The arrow obtained directly from the written operand forest on the ordered
source word. A missing local structural license or unsupported child gives no arrow. -/
noncomputable def operandWordWith
    (wire : ∀ {Λ Θ : List S.SortType}, Renaming Θ Λ → Option (Word r B Λ ⟶ Word r B Θ))
    (ts : Assignment (Term S Γ) Δ) : Option (Word r B Γ ⟶ Input r B Δ) :=
  match operandBlocks ts (fun i => termBlock (r := r) (B := B) (ts i)) with
  | none => none
  | some block => do
      let route ← wire (fun i => block.occurrences i)
      return route ≫ block.compute ≫ orderedInputPresentation r Δ (r.carrier B)

/-- Use the licensed circuits of the specified structural convention to evaluate
this literal operand forest on its ordered word. -/
noncomputable def operandWord (ts : Assignment (Term S Γ) Δ) :
    Option (Word r B Γ ⟶ Input r B Δ) :=
  operandWordWith (fun {_ _} ρ => routeWord F (@ρ)) ts

/-- The variable forest on its own profile yields the designated presentation
itself, for all arities and all actual input quotients. -/
theorem operandWord_identity (Γ : List S.SortType) :
    operandWord F (Δ := Γ) (⟨fun i => .var i⟩ : Assignment (Term S Γ) Γ) =
      some (orderedInputPresentation r Γ (r.carrier B)) := by
  classical
  have hv := variablePositions_vars (S := S) (allPositions Γ)
  unfold operandWord operandWordWith operandBlocks
  rw [show variablePositions Γ (⟨fun i => .var i⟩ : Assignment (Term S Γ) Γ) =
    some (allPositions Γ) from hv]
  change (do
    let route ← routeWord F (fun {s} (i : Var Γ s) => i)
    return route ≫ 𝟙 _ ≫ orderedInputPresentation r Γ (r.carrier B)) = _
  rw [routeWord_identity]
  simp

/-- A tensor evaluation of the original ordered children on this particular input
quotient. Its only eligibility condition is factorization of the computed word map. -/
structure OperandForest (Γ Δ : List S.SortType) where
  /-- The literal terms at the primitive's ordered argument positions. -/
  terms : ∀ {s}, Var Δ s → Term S Γ s
  /-- This specific computed arrow factors through the actual source input. -/
  descends : ∃ f : Input r B Γ ⟶ Input r B Δ, operandWord F ⟨@terms⟩ =
    some (orderedInputPresentation r Γ (r.carrier B) ≫ f)

namespace OperandForest

variable {F}

/-- The descended arrow computing all original children at once. -/
noncomputable def map (a : OperandForest F Γ Δ) : Input r B Γ ⟶ Input r B Δ :=
  Classical.choose a.descends

/-- Computing on the original word recovers the descended map. -/
theorem map_spec (a : OperandForest F Γ Δ) :
    operandWord F ⟨@a.terms⟩ = some (orderedInputPresentation r Γ (r.carrier B) ≫ a.map) :=
  Classical.choose_spec a.descends

/-- Two realizations of the same written children agree on every actual input.
This also covers different proofs of their eligibility. -/
theorem map_eq_of_terms (a b : OperandForest F Γ Δ)
    (h : ∀ {s} (i : Var Δ s), a.terms i = b.terms i) : a.map = b.map := by
  have eqTerms : (⟨@a.terms⟩ : Assignment (Term S Γ) Δ) = ⟨@b.terms⟩ := Assignment.ext h
  apply orderedInput_ext r Γ (r.carrier B)
  exact Option.some.inj (a.map_spec.symm.trans ((congrArg (operandWord F) eqTerms).trans b.map_spec))

/-- Interpret a complete typed forest at arbitrary generalized stages. -/
noncomputable def stages (a : OperandForest F Γ Δ) :
    ProgramTerm.StageValue (Input r B Γ) (Input r B Δ) :=
  ProgramTerm.StageValue.ofTotal a.map

/-- The literal variable family always descends to the identity on its actual input. -/
noncomputable def identity (F : Structure.{u,v,w,t,h,d,hp,dp} r B) (Γ : List S.SortType) :
    OperandForest F Γ Γ where
  terms i := .var i
  descends := ⟨𝟙 _, by simpa only [Category.comp_id] using operandWord_identity F Γ⟩

/-- On the actual input the identity forest is the identity morphism. -/
theorem identity_map (F : Structure.{u,v,w,t,h,d,hp,dp} r B) (Γ : List S.SortType) :
    (identity F Γ).map = 𝟙 _ := by
  apply orderedInput_ext r Γ (r.carrier B)
  exact Option.some.inj ((identity F Γ).map_spec.symm.trans
    (by simpa only [Category.comp_id] using operandWord_identity F Γ))

end OperandForest

end SHIGURE.SemanticChanges.CanonicalPrimitive.Intrinsic
