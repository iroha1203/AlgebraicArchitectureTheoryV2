import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineConsumer
import Lean

/-! Diagnostic-only actual chart carriers; no whole point-equivalence proof is registered. -/
universe u e
noncomputable section
namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
open CategoryTheory MvPolynomial PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine
private theorem aeval_map_coefficients {R A S : Type u}
    [ringR : CommRing R] [ringA : CommRing A] [ringS : CommRing S]
    [algRA : Algebra R A] [algAS : Algebra A S] [algRS : Algebra R S] {ι : Type e}
    (commutes : (algebraMap A S).comp (algebraMap R A) = algebraMap R S)
    (x : ι → S) (p : MvPolynomial ι R) :
    MvPolynomial.aeval x (MvPolynomial.map (algebraMap R A) p) =
      MvPolynomial.aeval x p := by
  change MvPolynomial.eval₂ (algebraMap A S) x (MvPolynomial.map (algebraMap R A) p) =
    MvPolynomial.eval₂ (algebraMap R S) x p
  rw [MvPolynomial.eval₂_map, commutes]

private theorem scalar_valueLocus {R A S : Type u}
    [ringR : CommRing R] [ringA : CommRing A] [ringS : CommRing S]
    [algRA : Algebra R A] [algAS : Algebra A S] [algRS : Algebra R S] {q s t : ℕ}
    (commutes : (algebraMap A S).comp (algebraMap R A) = algebraMap R S)
    (equations : Fin s → MvPolynomial (Fin q) R)
    (units : Fin t → MvPolynomial (Fin q) R) (y : Fin q → S) :
    y ∈ @PolynomialEvaluationChart.valueLocus A ringA q s t
      (fun j => MvPolynomial.map (algebraMap R A) (equations j))
      (fun j => MvPolynomial.map (algebraMap R A) (units j)) S ringS algAS ↔
    y ∈ @PolynomialEvaluationChart.valueLocus R ringR q s t equations units S ringS algRS := by
  change ((∀ j, MvPolynomial.aeval y (MvPolynomial.map (algebraMap R A) (equations j)) = 0) ∧
    ∀ j, IsUnit (MvPolynomial.aeval y (MvPolynomial.map (algebraMap R A) (units j)))) ↔
    ((∀ j, MvPolynomial.aeval y (equations j) = 0) ∧ ∀ j, IsUnit (MvPolynomial.aeval y (units j)))
  simp only [aeval_map_coefficients commutes]

private def scalarValueEquiv {R A S : Type u} {X : Type*}
    [ringR : CommRing R] [ringA : CommRing A] [ringS : CommRing S]
    [algRA : Algebra R A] [algAS : Algebra A S] [algRS : Algebra R S] {q s t : ℕ}
    (commutes : (algebraMap A S).comp (algebraMap R A) = algebraMap R S)
    (equations : Fin s → MvPolynomial (Fin q) R)
    (units : Fin t → MvPolynomial (Fin q) R) (value : X → Fin q → S) :
    {z : X // value z ∈ @PolynomialEvaluationChart.valueLocus A ringA q s t
      (fun j => MvPolynomial.map (algebraMap R A) (equations j))
      (fun j => MvPolynomial.map (algebraMap R A) (units j)) S ringS algAS} ≃
    {z : X // value z ∈ @PolynomialEvaluationChart.valueLocus R ringR q s t equations units S ringS algRS} :=
  Equiv.subtypeEquivRight (fun z =>
    @scalar_valueLocus R A S ringR ringA ringS algRA algAS algRS q s t
      commutes equations units (value z))

private def scalarPullbackPointEquiv {R A S : Type u}
    [ringR : CommRing R] [ringA : CommRing A] [ringS : CommRing S]
    [algRA : Algebra R A] [algRS : Algebra R S] {q s t : ℕ}
    (C : PolynomialEvaluationChart A) (noUnits : C.unitCount = 0)
    (evaluation : Fin q → MvPolynomial (Fin C.coordinateCount) A)
    (equations : Fin s → MvPolynomial (Fin q) R)
    (units : Fin t → MvPolynomial (Fin q) R) (f : A →ₐ[R] S) :
    letI : Algebra A S := f.toRingHom.toAlgebra
    (PolynomialEvaluationChart.pullback C.equation evaluation
      (fun j => MvPolynomial.map (algebraMap R A) (equations j))
      (fun j => MvPolynomial.map (algebraMap R A) (units j))).Point (R := S) ≃
    {z : C.Point (R := S) // (fun j => MvPolynomial.aeval z.val (evaluation j)) ∈
      @PolynomialEvaluationChart.valueLocus R ringR q s t equations units S ringS algRS} := by
  letI : Algebra A S := f.toRingHom.toAlgebra
  have commutes : (algebraMap A S).comp (algebraMap R A) = algebraMap R S :=
    RingHom.ext (fun r => f.commutes r)
  exact {
    toFun := fun x => by
      have h := (PolynomialEvaluationChart.pullback_pointCondition C.equation evaluation
        (fun j => MvPolynomial.map (algebraMap R A) (equations j))
        (fun j => MvPolynomial.map (algebraMap R A) (units j)) x.val).mp x.property
      exact ⟨⟨x.val,⟨h.1,fun j => Fin.elim0 (Fin.cast noUnits j)⟩⟩,
        (scalar_valueLocus commutes equations units _).mp h.2⟩
    invFun := fun x =>
      ⟨x.val.val,(PolynomialEvaluationChart.pullback_pointCondition C.equation evaluation
        (fun j => MvPolynomial.map (algebraMap R A) (equations j))
        (fun j => MvPolynomial.map (algebraMap R A) (units j)) x.val.val).mpr
          ⟨x.val.property.1,(scalar_valueLocus commutes equations units _).mpr x.property⟩⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
  {q s t : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) P Q same edge side a i τ)
  (equations : Fin s → MvPolynomial (Fin q) R)
  (units : Fin t → MvPolynomial (Fin q) R)

/-- Each original i/theory component has its ordinary finite equality/unit
chart. The original candidate equations and inverse variables remain in its
coefficient ring and base equations; no global finiteness of theory indices is asserted. -/
def componentConditionalChart (i : I)
    (τ : diagramPolynomialTheory (P i)
      (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) :
    PolynomialEvaluationChart (BaseRing (R := R) (P i)) :=
  FinitePolynomialEndpointEvaluation.conditionalChart (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side))
    (theoryFixedModel (P i)
      (originalVertexFromShape P Q same i (selectedVertex Q edge side)) a.of τ).1
    (theoryFixedModel (P i)
      (originalVertexFromShape P Q same i (selectedVertex Q edge side)) a.of τ).2
    (polynomials i τ)
    (fun j => MvPolynomial.map (algebraMap R (BaseRing (R := R) (P i))) (equations j))
    (fun j => MvPolynomial.map (algebraMap R (BaseRing (R := R) (P i))) (units j))

/-- Desired carriers only, using precisely the original declaration inputs. -/
private def diagnosticCarrierPair (i : I)
    (τ : diagramPolynomialTheory (P i)
      (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base)
    (f : BaseRing (R := R) (P i) →ₐ[R] S) : Type u × Type u :=
  letI : Algebra (BaseRing (R := R) (P i)) S := f.toRingHom.toAlgebra
  ((componentConditionalChart P Q same edge side a polynomials equations units i τ).Point (R := S),
    {z : RelativePoint (R := R) (S := S) (P i)
      (originalVertexFromShape P Q same i (selectedVertex Q edge side))
      (theoryFixedModel (P i)
        (originalVertexFromShape P Q same i (selectedVertex Q edge side)) a.of τ).1
      (theoryFixedModel (P i)
        (originalVertexFromShape P Q same i (selectedVertex Q edge side)) a.of τ).2 f //
      chartValue (S := S) P Q same edge side a polynomials ⟨i,τ,f,z⟩ ∈
        PolynomialEvaluationChart.valueLocus equations units S})

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

namespace ConditionalAffineCarrierAST
/-- Diagnostic-only beta/zeta/eta normalization and an explicit owner allowlist. -/
private def normalize (owners : List Lean.Name) : Nat → Lean.Expr → Lean.MetaM Lean.Expr
  | 0, expression => pure expression
  | fuel + 1, raw => do
    let expression := raw.consumeMData
    if owners.any (fun owner => expression.getAppFn.isConstOf owner) then
      let .const name levels := expression.getAppFn | Lean.throwError "COND2_CARRIER_AST owner head"
      let info ← Lean.getConstInfo name
      let some value := info.value? | Lean.throwError "COND2_CARRIER_AST no owner value"
      return ← normalize owners fuel ((value.instantiateLevelParams info.levelParams levels).beta expression.getAppArgs)
    match expression with
    | .app f a =>
      let f ← normalize owners fuel f
      let a ← normalize owners fuel a
      match f with
      | .lam _ _ body _ => normalize owners fuel (body.instantiate1 a)
      | _ => pure (.app f a)
    | .lam _ domain body bi =>
      return (Lean.Expr.lam `_ (← normalize owners fuel domain) (← normalize owners fuel body) bi).eta
    | .forallE _ domain body bi => return .forallE `_ (← normalize owners fuel domain) (← normalize owners fuel body) bi
    | .letE _ _ assigned body _ => normalize owners fuel (body.instantiate1 assigned)
    | .proj name index major => return .proj name index (← normalize owners fuel major)
    | .const name levels => pure (.const name (levels.map Lean.Level.normalize))
    | .sort level => pure (.sort level.normalize)
    | _ => pure expression

/-- Diagnostic-only compact expression-node label. -/
private def node (expression : Lean.Expr) : String :=
  match expression.consumeMData with
  | .const name levels => s!"const:{name}/levels={levels}"
  | .fvar id => s!"fvar:{id.name}"
  | .bvar index => s!"bvar:{index}"
  | .proj name index _ => s!"proj:{name}.{index}"
  | .app _ _ => s!"app:{expression.getAppFn.constName?}/argc={expression.getAppNumArgs}"
  | .lam _ _ _ _ => "lambda"
  | .forallE _ _ _ _ => "forall"
  | .sort level => s!"sort:{level}"
  | _ => "other"

/-- Diagnostic-only bounded structural difference; no definitional equality search. -/
private def firstDiff : Nat → String → Lean.Expr → Lean.Expr → Option String
  | 0, path, _, _ => some s!"{path}:fuel"
  | fuel + 1, path, left, right =>
    if left == right then none else
    match left, right with
    | .app lf la, .app rf ra =>
      (firstDiff fuel (path ++ ".fn") lf rf).orElse fun _ => firstDiff fuel (path ++ ".arg") la ra
    | .lam _ ld lb _, .lam _ rd rb _ | .forallE _ ld lb _, .forallE _ rd rb _ =>
      (firstDiff fuel (path ++ ".domain") ld rd).orElse fun _ => firstDiff fuel (path ++ ".body") lb rb
    | .proj ln li lm, .proj rn ri rm =>
      if ln == rn && li == ri then firstDiff fuel (path ++ ".major") lm rm
      else some s!"{path}: {node left} VS {node right}"
    | _, _ => some s!"{path}: {node left} VS {node right}"

/-- Diagnostic-only finite size sample; depth8 visits at most3280 nodes
even with ternary lets, and does not unfold or compare definitions. -/
private def sampleNodes : Nat → Lean.Expr → Nat
  | 0, _ => 0
  | fuel + 1, expression =>
    match expression.consumeMData with
    | .app f a => 1 + sampleNodes fuel f + sampleNodes fuel a
    | .lam _ domain body _ | .forallE _ domain body _ =>
      1 + sampleNodes fuel domain + sampleNodes fuel body
    | .letE _ domain value body _ =>
      1 + sampleNodes fuel domain + sampleNodes fuel value + sampleNodes fuel body
    | .proj _ _ major => 1 + sampleNodes fuel major
    | _ => 1

open SHIGURE.ConstrainedChanges SHIGURE.PolynomialRealizations SHIGURE.SemanticChanges
  SHIGURE.SemanticChanges.CompletionCandidates
  SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
  SHIGURE.ConstrainedChanges.PolynomialTotalTerminals
  SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
  SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
  SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAffine
  SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

run_cmd Lean.Elab.Command.liftTermElabM do
  let pairName ← Lean.resolveGlobalConstNoOverloadCore
    `SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.diagnosticCarrierPair
  let pairInfo ← Lean.getConstInfo pairName
  let some pairValue := pairInfo.value? | Lean.throwError "missing carrier probe"
  if pairValue.hasExprMVar || pairValue.hasLevelMVar || pairValue.hasFVar || pairValue.hasSorry then
    Lean.throwError "unresolved carrier probe"
  Lean.Meta.forallTelescope pairInfo.type fun args _ => do
    let pair ← normalize [] 192 (pairValue.beta args)
    let pairArgs := pair.getAppArgs
    if !pair.getAppFn.isConstOf ``Prod.mk || pairArgs.size != 4 then
      Lean.throwError "carrier probe did not beta/zeta normalize to pair"
    let factoryText : String := "let v := originalVertexFromShape P Q same i (selectedVertex Q edge side)\nlet B := theoryFixedModel (P i) v a.of τ\n@SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.scalarPullbackPointEquiv\n  R (FinitePolynomialCandidateBaseChange.BaseRing (R := R) (P i)) S\n  inferInstance (inferInstance : CommRing (FinitePolynomialCandidateBaseChange.BaseRing (R := R) (P i))) inferInstance\n  (inferInstance : Algebra R (FinitePolynomialCandidateBaseChange.BaseRing (R := R) (P i)))\n  (inferInstance : Algebra R S) q s t\n  (FinitePolynomialEndpointAffine.chart (R := R) (P i) v B.1 B.2) rfl\n  (polynomials i τ) equations units f"
    let .ok parsedTermSyntax := Lean.Parser.runParserCategory (← Lean.getEnv) `term factoryText
      | Lean.throwError "parse owning factory"
    IO.eprintln "COND2_CARRIER_AST BEFORE_SINGLE_FACTORY_ELAB"
    let call ← Lean.Elab.Term.withoutErrToSorry (Lean.Elab.Term.elabTerm parsedTermSyntax none)
    IO.eprintln "COND2_CARRIER_AST AFTER_SINGLE_FACTORY_ELAB"
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let call ← Lean.instantiateMVars call
    let callType ← Lean.instantiateMVars (← Lean.Meta.inferType call)
    if call.hasExprMVar || call.hasLevelMVar || call.hasSorry ||
      callType.hasExprMVar || callType.hasLevelMVar || callType.hasSorry then
      Lean.throwError "unresolved owning factory application"
    IO.eprintln "COND2_CARRIER_AST SINGLE_FACTORY_SYNTH_GUARD_MVAR0"
    let callType ← normalize [] 192 callType
    if !callType.getAppFn.isConstOf ``Equiv || callType.getAppArgs.size != 2 then
      Lean.throwError "owning factory result not Equiv"
    let actualArgs := callType.getAppArgs
    for (tag, owners) in [("RAW", ([] : List Lean.Name)),
      ("INSTANCE_ONE_DELTA", [``inferInstance]),
      ("COMBINED_INSTANCE_COMPONENT_RELATIVE",
        [``inferInstance,
          `SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.componentConditionalChart,
          `SHIGURE.ConstrainedChanges.FinitePolynomialEndpointEvaluation.conditionalChart,
          `SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute.RelativePoint])] do
      for j in [:2] do
        let expected ← normalize owners 192 pairArgs[j+2]!
        let actual ← normalize owners 192 actualArgs[j]!
        IO.eprintln s!"COND2_CARRIER_AST {tag} SIDE={j} EXPECTED={node expected} ACTUAL={node actual} IDENTICAL={expected == actual} FIRST={firstDiff 1024 "carrier" expected actual}"
  IO.eprintln "COND2_CARRIER_AST END NO_ISDEFEQ_NO_WHNF_NO_EQUIVALENCE_PROOF"
end ConditionalAffineCarrierAST
