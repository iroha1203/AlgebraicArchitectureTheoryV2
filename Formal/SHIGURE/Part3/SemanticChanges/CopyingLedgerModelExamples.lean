import Formal.SHIGURE.Part3.SemanticChanges.CopyingProjectionModelExamples
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMaps

/-! # The fixed-parameter ledger as an actual translated model map

The split theory has `apply` and `compact`, each with state and parameter
arguments. The atomic theory has only `apply`. The actual interpretation
replaces `compact` by the state variable in that same two-sort context.
Thus external parameters remain a carrier sort, and the primitive syntax
implements the empty execution word of Example 7.3.

## Implementation notes

The arithmetic and every finite execution word use the existing ledger API.
Only its connection to typed primitive models and copying sheaf maps is
constructed here. The read quantity and the parameter carrier use identity
maps. All commutative rings, including the zero ring, supply the models and
preserving arrows; nontriviality is used only for noninjectivity.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CopyingLedgerExamples
open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
open CopyingProjectionExamples

/-- The source has two named operations, both with an actual parameter input. -/
inductive OperationName : Type u where
  | apply
  | compact

/-- The target vocabulary contains the atomic update and no compaction symbol. -/
abbrev TargetOperation := PUnit.{u+1}

/-- The source and target use the same three sort names and different operation names. -/
def translation : Translation (signature OperationName.{u}) (signature TargetOperation.{u}) id where
  operation
    | .total .apply => (Translation.identity (signature TargetOperation)).operation (.total PUnit.unit)
    | .total .compact => .var .here
    | .partialOp p => nomatch p
    | .quantity q => (Translation.identity (signature TargetOperation)).operation (.quantity q)
  relation r := nomatch r
  partialDomain p := nomatch p

/-- Compaction is interpreted by the empty execution's state variable. -/
theorem translation_compact : translation.operation (.total .compact) = .var .here := rfl

/-- The replacement state variable is derivably total on the full state/parameter context. -/
private def compactTotal : Derivation (theory TargetOperation.{u}) .truth
    (translation.operation (.total .compact)).defined := by
  let body : Formula (signature TargetOperation.{u})
      [SortName.state, SortName.state, SortName.parameter] :=
    .atom (.eq (.there .here) .here)
  change Derivation (theory TargetOperation.{u})
    (.truth : Formula (signature TargetOperation.{u}) [SortName.state, SortName.parameter]) body.ex
  have witness : Derivation (theory TargetOperation.{u})
      (body.rename (Renaming.openHead
        (Var.here : Var [SortName.state, SortName.parameter] SortName.state))) body.ex :=
    Derivation.existsIntro (T := theory TargetOperation.{u})
      (Γ := [SortName.state, SortName.parameter]) (s := SortName.state) body Var.here
  change Derivation (theory TargetOperation.{u})
    (.atom (.eq (Var.here : Var [SortName.state, SortName.parameter] SortName.state) Var.here))
    body.ex at witness
  exact Derivation.cut
    (Derivation.eqRefl (T := theory TargetOperation.{u})
      (Var.here : Var [SortName.state, SortName.parameter] SortName.state)) witness

/-- An actual theory interpretation, with totality supplied by primitive graph derivations. -/
def interpretation : Interpretation (theory OperationName.{u}) (theory TargetOperation.{u}) where
  onSort := id
  translation := translation
  total e := match e with
    | .apply => (Interpretation.identity (theory TargetOperation)).total PUnit.unit
    | .compact => compactTotal
  quantity q := (Interpretation.identity (theory TargetOperation)).quantity q
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves n := nomatch n

variable (R : Type u) [CommRing R]

/-- The original split-ledger functions now take their parameter as a typed argument. -/
def splitStep (lam mu : R) : OperationName.{u} → R × R → R → R × R
  | .apply, x, a => (x.1 + lam * a, x.2 + (1 - lam) * a)
  | .compact, x, a => (x.1 + mu * a, x.2 - mu * a)

/-- The atomic ledger's sole primitive is parameterized addition. -/
def atomicStep : TargetOperation.{u} → R → R → R := fun _ x a => x + a

/-- The source model retains the full parameter carrier and its read quantity. -/
def splitModel (lam mu : R) : Model (theory OperationName.{u}) :=
  model (splitStep R lam mu) (Ledger.splitRead R)

/-- The target model retains that same parameter carrier and value carrier. -/
def atomicModel : Model (theory TargetOperation.{u}) := model (atomicStep R) (Ledger.atomicRead R)

/-- The actual carrier family is sum on state and identity on both fixed sorts. -/
def nativeMaps (lam mu : R) : CarrierMaps interpretation (splitModel R lam mu) (atomicModel R) :=
  carrierMaps (P := R) (O := R) (Ledger.splitRead R)

/-- The previously proved forward equation gives both parameterized generator squares. -/
theorem projection_step (lam mu : R) (e : OperationName.{u}) (x : R × R) (a : R) :
    Ledger.splitRead R (splitStep R lam mu e x a) =
      match e with
      | .apply => Ledger.splitRead R x + a
      | .compact => Ledger.splitRead R x := by
  cases e with
  | apply =>
    have h := @Ledger.projection_forward R _ lam mu
      Ledger.SplitSort.state Ledger.SplitSort.state (.apply a) x True.intro
    exact h.2
  | compact =>
    have h := @Ledger.projection_forward R _ lam mu
      Ledger.SplitSort.state Ledger.SplitSort.state (.compact a) x True.intro
    exact h.2

/-- The identity replacement of a target primitive evaluates at its typed native graph. -/
private theorem target_operation_evaluates (op : Operation (signature TargetOperation.{u}))
    (xs : Assignment (atomicModel R).obj.carrier op.arity.inputs)
    (y : (atomicModel R).obj.carrier op.arity.output) :
    ((Translation.identity (signature TargetOperation)).operation op).Evaluates
      (atomicModel R).obj (xs.mapSorts id) y ↔ (atomicModel R).obj.Graph op xs y := by
  apply Term.evaluates_app_at op (fun i => .var (i.mapSorts id)) (atomicModel R).obj
    (xs.mapSorts id) xs ?_ y
  intro s i
  exact (Term.evaluates_var_iff _ _ _ _).2 (Assignment.mapSorts_apply id xs i)

/-- The original sum and fixed-sort identities satisfy the actual replacement terms. -/
theorem native_preserves (lam mu : R) :
    PrimitivePreserves interpretation (splitModel R lam mu) (atomicModel R)
      (nativeMaps R lam mu) where
  total e xs := by
    cases e with
    | apply =>
      apply (target_operation_evaluates R (.total PUnit.unit) (xs.map (nativeMaps R lam mu)) _).2
      exact (Structure.graph_total_iff _ _ _ _).2
        (projection_step R lam mu .apply xs.head xs.tail.head).symm
    | compact =>
      apply (Term.evaluates_var_iff _ _ _ _).2
      exact (projection_step R lam mu .compact xs.head xs.tail.head).symm
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity q xs :=
    (target_operation_evaluates R (.quantity q) (xs.map (nativeMaps R lam mu)) _).2
      ((Structure.graph_quantity_iff _ _ _ _).2 rfl)

/-- The source-to-pullback arrow lies in the actual Part I model category. -/
def nativeArrow (lam mu : R) : splitModel R lam mu ⟶ interpretation.pullback.obj (atomicModel R) :=
  (native_preserves R lam mu).toModelHom

/-- Every native carrier value is retained by the primitive/model-arrow comparison. -/
theorem nativeArrow_apply (lam mu : R) (s) (x : (splitModel R lam mu).obj.carrier s) :
    (nativeArrow R lam mu).hom.onSort s x = nativeMaps R lam mu s x := rfl

/-- The parameter carrier is genuinely fixed, for all its elements. -/
theorem nativeArrow_parameter (lam mu a : R) :
    (nativeArrow R lam mu).hom.onSort .parameter a = a := rfl

/-- The observed value carrier is also fixed for all elements. -/
theorem nativeArrow_value (lam mu a : R) :
    (nativeArrow R lam mu).hom.onSort .value a = a := rfl

/-- The native model arrow retains the original noninjective sum map. -/
theorem nativeArrow_not_injective [Nontrivial R] (lam mu : R) :
    ¬ Function.Injective ((nativeArrow R lam mu).hom.onSort .state) :=
  Ledger.projection_not_injective R

/-- The original raw copying maps are constant realization of sum and both identities. -/
def rawMaps (B : Scheme.{u}) (lam mu : R) : CopyingTheory.CarrierMaps interpretation
    (endpoint B (splitStep R lam mu) (Ledger.splitRead R))
    (endpoint B (atomicStep R) (Ledger.atomicRead R)) :=
  fun s => constantCarrierMap B (nativeMaps R lam mu s)

/-- At every native section every raw map is the original explicitly given function. -/
theorem rawMaps_native (B : Scheme.{u}) (lam mu : R) (U : Over B) (s)
    (x : (splitModel R lam mu).obj.carrier s) :
    ((rawMaps R B lam mu s).val.app (op U)) (nativeState B U x) =
      nativeState B U (nativeMaps R lam mu s x) := rfl

/-- The copying equations hold on every section by the same native primitive squares. -/
theorem rawMaps_preserves (B : Scheme.{u}) (lam mu : R) :
    CopyingTheory.TranslatedPreserves interpretation
      (endpoint B (splitStep R lam mu) (Ledger.splitRead R))
      (endpoint B (atomicStep R) (Ledger.atomicRead R)) (rawMaps R B lam mu) where
  total e U xs := by
    apply (mem_constantFormula_iff (atomicModel R).obj _ _).2
    intro z
    have h := (native_preserves R lam mu).total e
      (nativeAssignmentAt (splitModel R lam mu).obj xs z)
    rw [← Term.mem_eval_iff, ← Term.holds_graph_iff] at h
    convert h using 1
    apply Assignment.ext
    intro s i
    cases i with
    | here => rfl
    | there i =>
      cases i with
      | here => rfl
      | there i =>
        cases i with
        | here => rfl
        | there i => exact nomatch i
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity q U xs := by
    apply (mem_constantFormula_iff (atomicModel R).obj _ _).2
    intro z
    have h := (native_preserves R lam mu).quantity q
      (nativeAssignmentAt (splitModel R lam mu).obj xs z)
    rw [← Term.mem_eval_iff, ← Term.holds_graph_iff] at h
    convert h using 1
    apply Assignment.ext
    intro s i
    cases i with
    | here => rfl
    | there i =>
      cases i with
      | here => rfl
      | there i => exact nomatch i

/-- The raw primitive equations recover the actual copying-model arrow. -/
def copyingArrow (B : Scheme.{u}) (lam mu : R) :
    endpoint B (splitStep R lam mu) (Ledger.splitRead R) ⟶
      (CopyingTheory.pullback interpretation B).obj (endpoint B (atomicStep R) (Ledger.atomicRead R)) :=
  (rawMaps_preserves R B lam mu).toModelHom

/-- Every carrier sheaf of the reconstructed arrow is the original raw sheaf map. -/
theorem copyingArrow_onSort (B : Scheme.{u}) (lam mu : R) (s) :
    (copyingArrow R B lam mu).hom.onSort s = rawMaps R B lam mu s := rfl

/-- The actual copying arrow fixes the entire external parameter sheaf. -/
theorem copyingArrow_parameter (B : Scheme.{u}) (lam mu : R) :
    (copyingArrow R B lam mu).hom.onSort .parameter = 𝟙 _ := rfl

/-- The actual copying arrow fixes the entire observed value sheaf. -/
theorem copyingArrow_value (B : Scheme.{u}) (lam mu : R) :
    (copyingArrow R B lam mu).hom.onSort .value = 𝟙 _ := rfl

/-- The replacement variable and the original empty execution have the same value. -/
theorem compact_empty_word (x : R × R) (a : R) :
    (interpretation.translation.operation (.total .compact)).Evaluates (atomicModel R).obj
      (Assignment.cons (Ledger.splitRead R x) (Assignment.cons a Assignment.empty))
      (((Ledger.atomic R).run ((Ledger.translation R).onEdge
        (s := Ledger.SplitSort.state) (t := Ledger.SplitSort.state) (.compact a))
        (Ledger.splitRead R x)).get True.intro) := by
  rfl

end SHIGURE.SemanticChanges.CopyingLedgerExamples
