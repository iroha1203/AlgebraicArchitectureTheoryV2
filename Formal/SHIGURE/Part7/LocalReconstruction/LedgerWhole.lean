import Formal.SHIGURE.Part7.LocalReconstruction.LedgerComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramLedgerExamples

/-! # The complete ledger diagram of Part 3

## Implementation notes

The actual whole diagram of Example 8.7 has four sorts. Two are fixed by
declaration, and the atomic state is fixed by its readout. We recover the
remaining split comparison together with its inverse from every such native
arrow. Conversely, the three graph equations suffice to construct a whole
diagram arrow. This tests all assignments of both original updates, the
projection, the atomic update and both observations.
-/

universe u

namespace SHIGURE.Reconstruction.SplitLedger

open CategoryTheory Polynomial PolynomialRealizations ConstrainedChanges
  ConstrainedChanges.LedgerWholeComparisons SemanticChanges
  SemanticChanges.CompletionCandidates

noncomputable section

variable {R : Type u} [CommRing R]

/-- The full native hom type includes the scalar and value components. -/
abbrev Native (D E : LedgerLinearData R) :=
  WholeDiagramComparison (ledgerDiagram D) (ledgerDiagram E)

namespace Native

variable {D E : LedgerLinearData R}

/-- Restrict a whole comparison to the two actual split-state families.
The native inverse equations give the two graph identities. -/
def state (f : Native D E) : StateIso R where
  hom := LinearGraph.read ((f.vertexIso PUnit.unit).hom .split)
  inv := LinearGraph.read ((f.vertexIso PUnit.unit).inv .split)
  hom_inv := by
    apply (inverse_iff _ _).mpr
    intro A x
    simp only [LinearGraph.app_read]
    funext j
    exact congrFun ((f.vertexIso PUnit.unit).toNaturalLinearStateIso.inv_hom_apply A .split
      (fun k => x ⟨k⟩)) j.down
  inv_hom := by
    apply (inverse_iff _ _).mpr
    intro A x
    simp only [LinearGraph.app_read]
    funext j
    exact congrFun ((f.vertexIso PUnit.unit).toNaturalLinearStateIso.hom_inv_apply A .split
      (fun k => x ⟨k⟩)) j.down

/-- The split graph is read on the original unlifted carrier. -/
theorem state_apply (f : Native D E) (A : Type u) [CommRing A] [Algebra R A]
    (v : Fin 2 → A) :
    act f.state.hom A v = (f.vertexIso PUnit.unit).hom.app A .split v := by
  funext j
  exact congrFun (LinearGraph.app_read ((f.vertexIso PUnit.unit).hom .split) A
    (fun i : Coord => v i.down)) ⟨j⟩

/-- The graph of a whole comparison preserves each recorded transition.
Preservation of the fixed input forces the same scalar on the target side. -/
theorem preserves (f : Native D E) : Preserves D.val E.val f.state.hom := by
  intro A v
  rw [state_apply]
  refine ⟨ledger_comparison_read D E f A v, ?_⟩
  intro op a
  rw [state_apply]
  let g := f.vertexIso PUnit.unit
  let xs : Assignment (fun s => Fin (ledgerRank s) → A) [.split, .parameter] :=
    Assignment.cons v (Assignment.cons (fun _ => a) Assignment.empty)
  have h : g.hom.app A .parameter (fun _ => a) = (fun _ => a) :=
    ledger_comparison_parameter D E f A _
  cases op with
  | apply =>
    have t := g.total_comm A .splitApply xs
    change g.hom.app A .split (D.val.step A .apply v a) =
      E.val.step A .apply (g.hom.app A .split v) (g.hom.app A .parameter (fun _ => a) (0 : Fin 1)) at t
    rw [h] at t
    exact t
  | compact =>
    have t := g.total_comm A .splitCompact xs
    change g.hom.app A .split (D.val.step A .compact v a) =
      E.val.step A .compact (g.hom.app A .split v) (g.hom.app A .parameter (fun _ => a) (0 : Fin 1)) at t
    rw [h] at t
    exact t

/-- The independent whole diagram determines a commuting split-state graph. -/
def read (f : Native D E) : Compare D.val E.val :=
  ⟨f.state, (commutes_steps _ _ _).mpr f.preserves⟩

/-- Equality at the split state suffices. The readout forces the atomic
component, and the original fixed-role equations force the other two. -/
theorem ext {f g : Native D E}
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] (v : Fin 2 → A),
      (f.vertexIso PUnit.unit).hom.app A .split v =
        (g.vertexIso PUnit.unit).hom.app A .split v) : f = g := by
  have e : (f.vertexIso PUnit.unit).hom = (g.vertexIso PUnit.unit).hom := by
    apply NaturalLinearStateFamily.ext
    intro A _ _ s v
    cases s with
    | split => exact h A v
    | single => rw [ledger_comparison_single D E f, ledger_comparison_single D E g]
    | parameter => rw [ledger_comparison_parameter D E f, ledger_comparison_parameter D E g]
    | value => rw [ledger_comparison_value D E f, ledger_comparison_value D E g]
  apply WholeDiagramComparison.matrices_injective
  funext v
  cases v
  funext s
  apply Units.ext
  change (f.vertexIso PUnit.unit).hom.matrices s = (g.vertexIso PUnit.unit).hom.matrices s
  rw [e]

end Native

/-- Extend a split graph by the identity on the other three roles. -/
def extend (F : LinearGraph R Coord Coord) : NaturalLinearStateFamily R id ledgerRank ledgerRank
  | .split => F.natural
  | .single | .parameter | .value =>
    { app := fun _ _ _ => LinearMap.id
      naturality := fun _ _ _ => rfl }

/-- Extending inverse state graphs by identities preserves their inverse equation. -/
private theorem extend_comp (f g : LinearGraph R Coord Coord)
    (h : f.comp g = LinearGraph.identity R Coord) :
    (extend g).comp (extend f) = identityLinearStateFamily R ledgerRank := by
  apply NaturalLinearStateFamily.ext
  intro A _ _ s v
  rw [NaturalLinearStateFamily.comp_app]
  cases s with
  | single | parameter | value => rfl
  | split =>
    have e := (inverse_iff f g).mp h (CommAlgCat.of R A) (fun k => v k.down)
    exact funext fun j => congrFun e ⟨j⟩

/-- Realize both comparison graphs on all four original state roles. -/
def stateFamily (g : StateIso R) : NaturalLinearStateIso R ledgerRank where
  hom := extend g.hom
  inv := extend g.inv
  hom_inv_id := extend_comp _ _ g.hom_inv
  inv_hom_id := extend_comp _ _ g.inv_hom

/-- The three graph conditions supply all native operation and quantity squares. -/
def original (D E : LedgerLinearData R) (f : Compare D.val E.val) :
    NaturalLinearModelIso (ledgerNaturalModel D) (ledgerNaturalModel E) where
  toNaturalLinearStateIso := stateFamily f.val
  total_comm A _ _ op xs := by
    have h := (commutes_steps _ _ _).mp f.property (CommAlgCat.of R A)
    cases op with
    | splitApply => exact (h (xs .here)).2 .apply ((xs (.there .here)) (0 : Fin 1))
    | splitCompact => exact (h (xs .here)).2 .compact ((xs (.there .here)) (0 : Fin 1))
    | singleApply => rfl
    | project =>
      funext k
      change Fin 1 at k
      rw [Subsingleton.elim k 0]
      exact (h (xs .here)).1.symm
  quantity_comm A _ _ q xs := by
    cases q with
    | splitRead =>
      funext k
      change Fin 1 at k
      rw [Subsingleton.elim k 0]
      exact (((commutes_steps _ _ _).mp f.property (CommAlgCat.of R A)) (xs .here)).1.symm
    | singleRead => rfl

/-- The whole comparison uses the same split graph at all primitive occurrences. -/
def toNative (D E : LedgerLinearData R) (f : Compare D.val E.val) : Native D E where
  vertexIso _ := original D E f
  shared_source e := nomatch e.2.2
  shared_target e := nomatch e.2.2
  fixed _ _ _ _ s _ := by
    rcases s with ⟨s, hs | hs⟩ <;> subst s <;> rfl
  square e := nomatch e.2.2
  parameter p := nomatch p

/-- All graph comparisons and all actual whole-diagram comparisons coincide. -/
def whole (D E : LedgerLinearData R) : Compare D.val E.val ≃ Native D E where
  toFun := toNative D E
  invFun := Native.read
  left_inv f := Subtype.ext (StateIso.ext (LinearGraph.read_natural f.val.hom))
  right_inv f := Native.ext fun A _ _ x => f.state_apply A x

end

end SHIGURE.Reconstruction.SplitLedger
