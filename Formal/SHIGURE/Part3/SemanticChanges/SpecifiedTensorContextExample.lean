import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorDeclarationContexts
import Mathlib.Data.Rat.Defs

/-! # Two same-typed partial operations distinguished by declaration restriction -/
open CategoryTheory
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.UnaryContextExample
open TensorRealization

/-- Setting 7.1 restriction fixture. Distinct labels p and q let a context retain one partial
operation while both have the same type. -/
inductive Name | p | q deriving DecidableEq

/-- The shared total theory has one sort and no primitive operations or Laws. -/
def totalTheory : TensorTheory.Presentation ℚ where
  signature := {
    SortType := Unit, Total := Empty, Quantity := Empty, Rel := Empty, Partial := Empty
    totalArity := Empty.elim, quantityArity := Empty.elim, relInputs := Empty.elim, partialArity := Empty.elim }
  fullDomain := ⟨inferInstance,inferInstance⟩
  LawName := Empty
  law := Empty.elim

/-- Setting 7.1 tensor example. Give both partial names the same unary profile over the rationals to
test selection independently of arity. -/
def theory : Specified.Presentation ℚ where
  totalTheory := totalTheory
  Rel := Empty
  Partial := Name
  relInputs := Empty.elim
  partialArity _ := ⟨[()],()⟩

/-- The base point of the example is the rational field itself. -/
def scalars := CommAlgCat.of ℚ ℚ

/-- One rank-one module. Both domains are the whole input. The first operation
is the canonical unary identity and the second is zero. -/
def model : Models theory scalars where
  obj := {
    toTensorStructure := {
      carrier := fun _ => ModuleCat.of ℚ ℚ
      total f := nomatch f
      quantity q := nomatch q }
    rel r := nomatch r
    dom := fun _ => ⊤
    partialValue := fun n => match n with
      | .p => (singleArgumentEquiv (fun _ : Unit => ModuleCat.of ℚ ℚ) ()).toLinearMap.comp
          (⊤ : Submodule ℚ (InputTensor ℚ (fun _ : Unit => ModuleCat.of ℚ ℚ) [()])).subtype
      | .q => 0 }
  property := ⟨fun _ => universallyInjective_of_retraction _ Submodule.topEquiv.symm.toLinearMap
    (LinearMap.ext fun x => Submodule.topEquiv.symm_apply_apply x), fun l => nomatch l⟩

/-- Retain the entire total theory together with just the named partial operation. -/
def keep (n : Name) : Specified.Context theory where
  total := {
    selected := totalTheory
    names := ⟨SignatureNames.identity _, Function.injective_id, Function.injective_id,
      Function.injective_id, Function.injective_id, Function.injective_id⟩
    lawName := id
    injectiveLaw := Function.injective_id
    law_eq := fun l => nomatch l }
  relations := ∅
  partials := {n}
  relationInputs r := nomatch r.val
  partialInputs := fun _ s _ => ⟨s, rfl⟩
  partialOutput := fun _ => ⟨(), rfl⟩

/-- Apply the retained concrete map in the restricted model to the pure input 1. -/
def atOne (n : Name) : ℚ :=
  let U := keep n
  let M := (pullback U.inclusion scalars).obj model
  let p : U.partials := ⟨n,rfl⟩
  let coordinate (s : U.selected.signature.SortType) : M.obj.carrier s ≅ ModuleCat.of ℚ ℚ := eqToIso rfl
  let x : InputTensor ℚ M.obj.carrier (U.selected.partialArity p).inputs :=
    PiTensorProduct.tprod ℚ (fun i => (coordinate i.1).inv (1 : ℚ))
  (coordinate _).hom (M.obj.partialValue p ⟨x, trivial⟩)

/-- The concrete Setting 7.1 example transports the pure unary input along the tensor carrier comparison; its coordinates remain one. -/
private theorem transport_ones {S : Signature.{0}} (f : S.SortType → theory.signature.SortType)
    (Γ : List S.SortType) (Δ : List theory.signature.SortType) (h : Γ.map f = Δ) :
    domainInputs (S := S) model.obj.toTensorStructure f Γ Δ h
        (PiTensorProduct.tprod ℚ (fun _ => (1 : ℚ))) =
      PiTensorProduct.tprod ℚ (fun _ => (1 : ℚ)) := by
  subst Δ
  change renamedArgumentsEquiv (S := S) model.obj.toTensorStructure f Γ
    (PiTensorProduct.tprod ℚ _) = _
  refine (renamedArgumentsEquiv_tprod (S := S) model.obj.toTensorStructure f Γ
    (fun _ => (1 : ℚ))).trans ?_
  apply congrArg (PiTensorProduct.tprod ℚ)
  funext j
  obtain ⟨i, rfl⟩ := (TensorPosition.mapEquiv f Γ).surjective j
  exact renameArguments_apply_mapEquiv (S := S) model.obj.toTensorStructure f Γ _ i

/-- The full-domain context and ranks coincide. Keeping p or q gives different answers. -/
theorem same_total_context_distinct_partial_values :
    (keep .p).total = (keep .q).total ∧ Name.q ∉ (keep .p).partials ∧
      Name.p ∉ (keep .q).partials ∧ atOne .p = 1 ∧ atOne .q = 0 := by
  refine ⟨rfl, fun h => Name.noConfusion h, fun h => Name.noConfusion h, ?_, rfl⟩
  let U := keep .p
  let p : U.partials := ⟨.p, rfl⟩
  let i := U.inclusion.substitution.mapScalars (algebraMap ℚ scalars)
  change singleArgumentEquiv (fun _ : Unit => ModuleCat.of ℚ ℚ) ()
    (domainInputs (S := U.selected.signature) model.obj.toTensorStructure i.onSort
      _ _ (i.partialInputs p) (PiTensorProduct.tprod ℚ (fun _ => (1 : ℚ)))) = 1
  rw [transport_ones]
  exact singleArgumentEquiv_tprod (fun _ : Unit => ModuleCat.of ℚ ℚ) () (fun _ => (1 : ℚ))

end SHIGURE.SemanticChanges.TensorTheory.Specified.UnaryContextExample
