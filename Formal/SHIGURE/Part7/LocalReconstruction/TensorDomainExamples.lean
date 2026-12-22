import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainArrows

/-! # An integer test distinguishing the three additional tensor entries

The empty input has tensor module isomorphic to the coefficient ring.
Every comparison fixes its unit tensor, so changing one of the three
entries at this input can obstruct even a noninvertible comparison.

## Implementation notes

At the nullary symbol of Theorem 22.2a(1) the comparison fixes the unit input even if
its carrier map vanishes. Using only unary tests with zero-valued operations could
conceal loss of membership because zero belongs to every submodule.
-/

noncomputable section

namespace SHIGURE.Reconstruction.TensorDomains.IntegerTests

open CategoryTheory ModuleGraphs TensorRealization

/-- A nullary relation and a partial constant with a common input type. -/
def signature : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Unit
  Partial := Unit
  Quantity := Empty
  totalArity t := nomatch t
  relInputs _ := []
  partialArity _ := ⟨[], ()⟩
  quantityArity q := nomatch q

/-- All tests use the same table on the integers. -/
def ordinary : TensorGraphs.Object ℤ signature :=
  ⟨fun _ => Local.read (ModuleCat.of ℤ ℤ), (fun t => nomatch t), (fun q => nomatch q)⟩

/-- The input module of either nullary symbol is the empty tensor product. -/
abbrev Input := InputTensor ℤ ordinary.assemble.carrier []
/-- Both additional entries use the same integer coefficient model. -/
abbrev Output := ordinary.assemble.carrier ()

/-- A zero-valued partial operation with independently chosen relation and domain. -/
def table (P D : Submodule ℤ Input) : Object ℤ signature :=
  ⟨ordinary, fun _ => DomainTables.read P, fun _ => PartialTables.read D 0⟩

/-- A noninvertible comparison on the common carrier. -/
def erase : ordinary ⟶ ordinary :=
  ⟨fun _ => Local.graph 0, (fun t => nomatch t), (fun q => nomatch q)⟩

/-- The carrier component of the proposed comparison really is zero. -/
theorem erase_apply (s : signature.SortType) (x : ordinary.assemble.carrier s) :
    (TensorGraphs.Object.assembleMap erase).onSort s x = 0 :=
  DFunLike.congr_fun
    (Local.linear_graph (A := ordinary.carrier s) (B := ordinary.carrier s) 0) x

/-- Both positive tests permit enlargement. The carrier may even collapse. -/
def enlarge : Object.Hom (table ⊥ ⊥) (table ⊤ ⊤) where
  underlying := erase
  relation _ _ _ := Submodule.mem_top
  partialGraph _ _ y _ := ⟨Submodule.mem_top, (erase_apply _ y).symm⟩

/-- Enlarging the domains permits a comparison that identifies distinct points. -/
theorem enlarge_noninjective :
    ¬ Function.Injective ((TensorGraphs.Object.assembleMap enlarge.underlying).onSort ()) := by
  intro h
  letI : Nontrivial Output := inferInstanceAs (Nontrivial ℤ)
  obtain ⟨x, hx⟩ := exists_ne (0 : Output)
  exact hx (h ((erase_apply () x).trans (erase_apply () 0).symm))

/-- Test at the empty pure tensor, whose scalar coordinate is one. -/
def point : Input :=
  PiTensorProduct.tprod ℤ (fun i : TensorPosition ([] : List signature.SortType) => nomatch i.2)

/-- Its scalar coordinate separates the unit tensor from zero. -/
theorem point_ne_zero : point ≠ 0 := by
  intro h
  have e := congrArg (inputTensorUnit ℤ ordinary.assemble.carrier) h
  rw [point, inputTensorUnit_tprod, map_zero] at e
  exact one_ne_zero e

/-- At a nullary symbol every change of carriers fixes the unit argument. -/
theorem fixed_point (f : ordinary ⟶ ordinary) : Object.onInput f [] point = point := by
  unfold Object.onInput TensorDomainStructure.inputMap point
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext i
  exact nomatch i.2

/-- Losing relation membership alone prevents a comparison. -/
theorem cannot_shrink_relation : IsEmpty (Object.Hom (table ⊤ ⊤) (table ⊥ ⊤)) := by
  refine ⟨fun f => point_ne_zero ?_⟩
  have h : Object.onInput f.underlying [] point ∈ (⊥ : Submodule ℤ Input) :=
    f.relation () point Submodule.mem_top
  exact (fixed_point f.underlying).symm.trans h

/-- Losing the partial domain alone prevents a comparison. -/
theorem cannot_shrink_domain : IsEmpty (Object.Hom (table ⊤ ⊤) (table ⊤ ⊥)) := by
  refine ⟨fun f => point_ne_zero ?_⟩
  have h : Object.onInput f.underlying [] point ∈ (⊥ : Submodule ℤ Input) :=
    by
      obtain ⟨h, _⟩ := f.partialGraph () point 0 ⟨Submodule.mem_top, rfl⟩
      exact h
  exact (fixed_point f.underlying).symm.trans h

/-- Keep the full domain and specify a new output at its unit tensor. -/
def atUnit (v : Output) : (⊤ : Submodule ℤ Input) →ₗ[ℤ] Output :=
  (LinearMap.toSpanSingleton ℤ Output v).comp
    ((inputTensorUnit ℤ ordinary.assemble.carrier).toLinearMap.comp
      (⊤ : Submodule ℤ Input).subtype)

/-- The constructed linear operation realizes the requested value at the unit. -/
theorem atUnit_point (v : Output) :
    atUnit v ⟨point, Submodule.mem_top⟩ = v := by
  have h : ((inputTensorUnit ℤ ordinary.assemble.carrier).toLinearMap.comp
      (⊤ : Submodule ℤ Input).subtype) ⟨point, Submodule.mem_top⟩ = 1 :=
    inputTensorUnit_tprod ℤ ordinary.assemble.carrier _
  rw [atUnit, LinearMap.comp_apply, h, LinearMap.toSpanSingleton_apply_one]

/-- Vary only the partial graph, retaining its domain and relation membership. -/
def changed (v : Output) : Object ℤ signature :=
  ⟨ordinary, fun _ => DomainTables.read ⊤, fun _ => PartialTables.read ⊤ (atUnit v)⟩

/-- With both memberships unchanged, moving the zero output to a nonzero
one is still impossible for a linear comparison. -/
theorem cannot_change_value :
    ∃ v : Output, v ≠ 0 ∧ IsEmpty (Object.Hom (table ⊤ ⊤) (changed v)) := by
  letI : Nontrivial Output := inferInstanceAs (Nontrivial ℤ)
  obtain ⟨v, hv⟩ := exists_ne (0 : Output)
  refine ⟨v, hv, ⟨fun f => hv ?_⟩⟩
  have h : ∃ k : Object.onInput f.underlying [] point ∈ (⊤ : Submodule ℤ Input),
      atUnit v ⟨_, k⟩ = (TensorGraphs.Object.assembleMap f.underlying).onSort () 0 :=
    f.partialGraph () point 0 ⟨Submodule.mem_top, rfl⟩
  obtain ⟨k, hk⟩ := h
  have q : (⟨_, k⟩ : (⊤ : Submodule ℤ Input)) = ⟨point, Submodule.mem_top⟩ :=
    Subtype.ext (fixed_point f.underlying)
  exact (atUnit_point v).symm.trans
    ((congrArg (atUnit v) q.symm).trans (hk.trans (map_zero _)))

end SHIGURE.Reconstruction.TensorDomains.IntegerTests
