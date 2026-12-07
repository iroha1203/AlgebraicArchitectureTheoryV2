import ScratchD3.ReaderSemanticHostV30
import Mathlib.CategoryTheory.Functor.Category

/-! # Diagnostic-only original native generator naturality types

No native generator NatTrans or proof of its naturality is registered here.
The NatTrans constructor is applied only through its original app field, and
its remaining naturality domain is compared with the existing Host square
under exactly the same vertex, edge, model and comparison natBinderFVars.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- Diagnostic-only outer context; no actual naturality proof is registered. -/
private def diagnosticVertexNatContext (P : PolynomialDiagramSpec k)
    (v w : P.shape.Vertex) (e : v ⟶ w) : Prop :=
  ∀ (D E : SemanticDiagram P R) (a : D ⟶ E),
    (polynomialExecutionVertexTotal P v).map a ≫
        PolynomialTotalTerminals.diagramTotalChange E ⟨v, w, e⟩ =
      PolynomialTotalTerminals.diagramTotalChange D ⟨v, w, e⟩ ≫
        (polynomialExecutionVertexTotal P w).map a

end SHIGURE.ConstrainedChanges
end

namespace ReaderVertexNatAST
open CategoryTheory SHIGURE.ConstrainedChanges
open SHIGURE.PolynomialRealizations SHIGURE.SemanticChanges
open SHIGURE.SemanticChanges.CompletionCandidates

/-- Diagnostic-only bounded search through an expression, with no reduction. -/
private def findCall : Nat → Lean.Name → Lean.Expr → Option Lean.Expr
  | 0, _, _ => none
  | fuel + 1, name, raw =>
    let expression := raw.consumeMData
    if expression.getAppFn.isConstOf name then some expression
    else match expression with
    | .app f a => (findCall fuel name f).orElse fun _ => findCall fuel name a
    | .lam _ domain body _ | .forallE _ domain body _ =>
      (findCall fuel name domain).orElse fun _ => findCall fuel name body
    | .letE _ domain assigned body _ =>
      (findCall fuel name domain).orElse fun _ =>
        (findCall fuel name assigned).orElse fun _ => findCall fuel name body
    | .proj _ _ major => findCall fuel name major
    | _ => none

/-- Diagnostic-only beta/zeta normalization plus a single allowlisted owner definition. -/
private def rawNormalize (owner : Lean.Name) : Nat → Lean.Expr → Lean.MetaM Lean.Expr
  | 0, expression => pure expression
  | fuel + 1, raw => do
    let expression := raw.consumeMData
    if expression.getAppFn.isConstOf owner then
      let .const name levels := expression.getAppFn | Lean.throwError "READER_NAT_AST owner head"
      let info ← Lean.getConstInfo name
      let some value := info.value? | Lean.throwError "READER_NAT_AST no owner value"
      return ← rawNormalize owner fuel ((value.instantiateLevelParams info.levelParams levels).beta expression.getAppArgs)
    match expression with
    | .app f a =>
      let f ← rawNormalize owner fuel f
      let a ← rawNormalize owner fuel a
      match f with
      | .lam _ _ body _ => rawNormalize owner fuel (body.instantiate1 a)
      | _ => pure (.app f a)
    | .lam _ domain body bi => return .lam `_ (← rawNormalize owner fuel domain) (← rawNormalize owner fuel body) bi
    | .forallE _ domain body bi => return .forallE `_ (← rawNormalize owner fuel domain) (← rawNormalize owner fuel body) bi
    | .letE _ _ assigned body _ => rawNormalize owner fuel (body.instantiate1 assigned)
    | .proj name index major => return .proj name index (← rawNormalize owner fuel major)
    | .const name levels => pure (.const name (levels.map Lean.Level.normalize))
    | .sort level => pure (.sort level.normalize)
    | _ => pure expression

/-- Diagnostic-only head beta/zeta/delta step. Only named thin data
constructors are unfolded; no whnf, model family or native state is evaluated. -/
private def safeHead (allowed : Array Lean.Name) : Nat → Lean.Expr → Lean.MetaM Lean.Expr
  | 0, expression => pure expression
  | fuel + 1, raw => do
    let expression := raw.consumeMData
    match expression with
    | .letE _ _ value body _ => safeHead allowed fuel (body.instantiate1 value)
    | _ =>
      match expression.getAppFn with
      | .lam _ _ _ _ => safeHead allowed fuel (expression.getAppFn.beta expression.getAppArgs)
      | .const name levels =>
        if allowed.contains name then
          let info ← Lean.getConstInfo name
          let some value := info.value? | Lean.throwError "READER_NAT_AST missing thin constructor"
          safeHead allowed fuel ((value.instantiateLevelParams info.levelParams levels).beta expression.getAppArgs)
        else pure expression
      | _ => pure expression

/-- Diagnostic-only literal constructor field selection, checked against
Lean's projection metadata. It never unfolds an arbitrary major premise. -/
private def safeDataProjection (allowed : Array Lean.Name) (fuel : Nat)
    (expression : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let projectionNames := #[``CategoryTheory.Functor.obj, ``CategoryTheory.Functor.map,
    ``CategoryTheory.Category.toCategoryStruct, ``Sigma.fst, ``Sigma.snd]
  match expression.consumeMData with
  | .proj structureName field major =>
    if !((structureName == ``CategoryTheory.Functor && field < 2) ||
        (structureName == ``CategoryTheory.Category && field == 0) ||
        (structureName == ``Sigma && field < 2)) then
      return none
    let major ← safeHead allowed fuel major
    let .const ctor _ := major.getAppFn | return none
    match ← Lean.getConstInfo ctor with
    | .ctorInfo info =>
      if info.induct != structureName then return none
      return major.getAppArgs[info.numParams + field]?
    | _ => return none
  | expression =>
    let .const projection _ := expression.getAppFn | return none
    if !projectionNames.contains projection then return none
    let some projectionInfo := (← Lean.getEnv).getProjectionFnInfo? projection | return none
    let arguments := expression.getAppArgs
    let some major := arguments[projectionInfo.numParams]? | return none
    let major ← safeHead allowed fuel major
    if !major.getAppFn.isConstOf projectionInfo.ctorName then return none
    match ← Lean.getConstInfo projectionInfo.ctorName with
    | .ctorInfo info =>
      let some field := major.getAppArgs[info.numParams + projectionInfo.i]? | return none
      return some (Lean.mkAppN field (arguments.extract (projectionInfo.numParams + 1) arguments.size))
    | _ => return none

/-- Diagnostic-only beta/zeta/level normalization plus the explicit thin
constructor whitelist and literal Functor/Category data projections. Native
model definitions and the CoGrothendieck family F are never delta-reduced. -/
private def safeNormalize (allowed : Array Lean.Name) : Nat → Lean.Expr → Lean.MetaM Lean.Expr
  | 0, expression => pure expression
  | fuel + 1, raw => do
    let expression := raw.consumeMData
    if let some projected ← safeDataProjection allowed 32 expression then
      return ← safeNormalize allowed fuel projected
    if let .const name _ := expression.getAppFn then
      if allowed.contains name && name != ``CategoryTheory.Pseudofunctor.CoGrothendieck.category then
        return ← safeNormalize allowed fuel (← safeHead allowed 32 expression)
    match expression with
    | .app f a =>
      let f ← safeNormalize allowed fuel f
      let a ← safeNormalize allowed fuel a
      let joined := Lean.Expr.app f a
      if let some projected ← safeDataProjection allowed 32 joined then
        return ← safeNormalize allowed fuel projected
      match f with
      | .lam _ _ body _ => safeNormalize allowed fuel (body.instantiate1 a)
      | _ => pure joined
    | .lam _ domain body bi =>
      return .lam `_ (← safeNormalize allowed fuel domain) (← safeNormalize allowed fuel body) bi
    | .forallE _ domain body bi =>
      return .forallE `_ (← safeNormalize allowed fuel domain) (← safeNormalize allowed fuel body) bi
    | .letE _ _ value body _ => safeNormalize allowed fuel (body.instantiate1 value)
    | .proj name index major =>
      let joined := Lean.Expr.proj name index (← safeNormalize allowed fuel major)
      if let some projected ← safeDataProjection allowed 32 joined then
        return ← safeNormalize allowed fuel projected
      pure joined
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

run_cmd Lean.Elab.Command.liftTermElabM do
  let contextName ← Lean.resolveGlobalConstNoOverloadCore
    `SHIGURE.ConstrainedChanges.diagnosticVertexNatContext
  let hostSquare ← Lean.resolveGlobalConstNoOverloadCore
    `SHIGURE.ConstrainedChanges.polynomialExecution_generator_square
  let vertexOwner ← Lean.resolveGlobalConstNoOverloadCore
    `SHIGURE.ConstrainedChanges.polynomialExecutionVertexTotal
  let thinCtor ← Lean.resolveGlobalConstNoOverloadCore
    `SHIGURE.SemanticChanges.functorOfPointwiseHEq
  let categoryData ← Lean.resolveGlobalConstNoOverloadCore
    `CategoryTheory.Pseudofunctor.CoGrothendieck.category
  let allowed := #[vertexOwner, thinCtor, categoryData]
  let stamp ← IO.monoMsNow
  IO.eprintln s!"READER_NAT_AST START ms={stamp} WHITELIST={allowed} LITERAL_SIGMA_PROJECTION_ONLY"
  for root in [contextName, hostSquare, vertexOwner] do
    let info ← Lean.getConstInfo root
    let some value := info.value? | Lean.throwError "READER_NAT_AST no checked value {root}"
    if info.type.hasSorry || value.hasSorry || info.type.hasExprMVar || value.hasExprMVar ||
        info.type.hasLevelMVar || value.hasLevelMVar || info.type.hasFVar || value.hasFVar then
      Lean.throwError "READER_NAT_AST unresolved checked declaration {root}"
    IO.eprintln s!"READER_NAT_AST CONSTANT_GUARD {root} CLEAN"
  let contextInfo ← Lean.getConstInfo contextName
  Lean.Meta.forallTelescope contextInfo.type fun _ _ => do
    let natSource := "CategoryTheory.NatTrans (SHIGURE.ConstrainedChanges.polynomialExecutionVertexTotal (R := R) P v) (SHIGURE.ConstrainedChanges.polynomialExecutionVertexTotal (R := R) P w)"
    let .ok natSyntax := Lean.Parser.runParserCategory (← Lean.getEnv) `term natSource
      | Lean.throwError "READER_NAT_AST parse original NatTrans type"
    let natType ← Lean.Elab.Term.withoutErrToSorry (Lean.Elab.Term.elabTerm natSyntax none)
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let natType ← Lean.instantiateMVars natType
    let .const natName levels := natType.getAppFn
      | Lean.throwError "READER_NAT_AST expected actual NatTrans head"
    if natName != ``CategoryTheory.NatTrans then Lean.throwError "READER_NAT_AST unexpected NatTrans alias"
    let natInfo ← Lean.getConstInfo natName
    let ctorInfo ← Lean.getConstInfo ``CategoryTheory.NatTrans.mk
    if natInfo.levelParams != ctorInfo.levelParams then
      Lean.throwError "READER_NAT_AST constructor/inductive universe slots differ"
    let parameters := natType.getAppArgs
    let mut signature := ctorInfo.type.instantiateLevelParams ctorInfo.levelParams levels
    for parameter in parameters do
      match signature.consumeMData with
      | .forallE _ _ body _ => signature := body.instantiate1 parameter
      | _ => Lean.throwError "READER_NAT_AST constructor parameter arity"
    let .forallE appName appDomain _ _ := signature.consumeMData
      | Lean.throwError "READER_NAT_AST missing app binder"
    IO.eprintln s!"READER_NAT_AST CTOR_LEVELS={levels} PARAMETERS={parameters.size} FIELD={appName} APP_DOMAIN_HEAD={node appDomain}"
    let appSource := "fun D : SHIGURE.SemanticChanges.CompletionCandidates.SemanticDiagram P R => SHIGURE.ConstrainedChanges.PolynomialTotalTerminals.diagramTotalChange D ⟨v, w, e⟩"
    let .ok appSyntax := Lean.Parser.runParserCategory (← Lean.getEnv) `term appSource
      | Lean.throwError "READER_NAT_AST parse unchanged original app"
    let appTerm ← Lean.Elab.Term.withoutErrToSorry
      (Lean.Elab.Term.elabTerm appSyntax (some appDomain))
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let appTerm ← Lean.instantiateMVars appTerm
    let partialCtor := Lean.mkAppN (Lean.mkConst ``CategoryTheory.NatTrans.mk levels)
      (parameters.push appTerm)
    let partialType ← Lean.instantiateMVars (← Lean.Meta.inferType partialCtor)
    for expression in [natType, appTerm, partialCtor, partialType] do
      if expression.hasExprMVar || expression.hasLevelMVar || expression.hasSorry then
        Lean.throwError "READER_NAT_AST unresolved partial constructor"
    let .forallE naturalityName naturalityDomain _ _ := partialType.consumeMData
      | Lean.throwError "READER_NAT_AST partial constructor did not stop before naturality"
    IO.eprintln s!"READER_NAT_AST PARTIAL_CONSTRUCTOR_GUARD CLEAN NEXT_FIELD={naturalityName} DOMAIN_HEAD={node naturalityDomain} NO_NATURALITY_PROOF_SUPPLIED"
    let naturalityDomain :=
      if naturalityDomain.getAppFn.isConstOf ``autoParam || naturalityDomain.getAppFn.isConstOf ``optParam
      then naturalityDomain.getAppArgs[0]! else naturalityDomain
    Lean.Meta.forallTelescope naturalityDomain fun natBinderFVars expectedProp => do
      if natBinderFVars.size != 3 then Lean.throwError "READER_NAT_AST expected original D/E/a binders"
      let aDecl ← Lean.Meta.getFVarLocalDecl natBinderFVars[2]!
      let actualSource := "SHIGURE.ConstrainedChanges.polynomialExecution_generator_square P " ++
        aDecl.userName.toString ++ " ⟨v, w, e⟩"
      let .ok actualSyntax := Lean.Parser.runParserCategory (← Lean.getEnv) `term actualSource
        | Lean.throwError "READER_NAT_AST parse unchanged Host application"
      let actualProof ← Lean.Elab.Term.withoutErrToSorry
        (Lean.Elab.Term.elabTerm actualSyntax none)
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let actualProof ← Lean.instantiateMVars actualProof
      let actualProp ← Lean.instantiateMVars (← Lean.Meta.inferType actualProof)
      for expression in [expectedProp, actualProof, actualProp] do
        if expression.hasExprMVar || expression.hasLevelMVar || expression.hasSorry then
          Lean.throwError "READER_NAT_AST unresolved Host application/target"
      if !expectedProp.getAppFn.isConstOf ``Eq || !actualProp.getAppFn.isConstOf ``Eq then
        Lean.throwError "READER_NAT_AST expected homogeneous naturality equality"
      let expected := expectedProp.getAppArgs
      let actual := actualProp.getAppArgs
      if expected.size != 3 || actual.size != 3 then Lean.throwError "READER_NAT_AST Eq arity"
      IO.eprintln s!"READER_NAT_AST SAME_LOCAL_CONTEXT D={node natBinderFVars[0]!} E={node natBinderFVars[1]!} A={node natBinderFVars[2]!} ACTUAL_HOST_TERM_HEAD={node actualProof}"
      for mode in [:2] do
        let label := if mode == 0 then "RAW_BETA_ZETA_LEVEL" else "SAFE_FUNCTOR_CATEGORY_LITERAL_TUPLES_LEVEL"
        for index in [:3] do
          let left ← if mode == 0 then rawNormalize `ReaderVertexNatAST.noDelta 256 expected[index]!
            else safeNormalize allowed 256 expected[index]!
          let right ← if mode == 0 then rawNormalize `ReaderVertexNatAST.noDelta 256 actual[index]!
            else safeNormalize allowed 256 actual[index]!
          IO.eprintln s!"READER_NAT_AST {label} EQARG{index} IDENTICAL={left == right} FIRST={firstDiff 1024 "eqarg" left right} HEADS={node left}/{node right} SAMPLED_NODES_DEPTH8={sampleNodes 8 left}/{sampleNodes 8 right}"
          if index == 0 || left.getAppFn.isConstOf ``CategoryTheory.CategoryStruct.comp then
            let la := left.getAppArgs
            let ra := right.getAppArgs
            let limit := min (if index == 0 then 4 else 5) (min la.size ra.size)
            for slot in [:limit] do
              IO.eprintln s!"READER_NAT_AST {label} EQARG{index}_DICT_OR_END{slot} IDENTICAL={la[slot]! == ra[slot]!} FIRST={firstDiff 512 "slot" la[slot]! ra[slot]!} HEADS={node la[slot]!}/{node ra[slot]!}"
  IO.eprintln "READER_NAT_AST END NO_ACTUAL_NATTRANS_OR_NATURALITY_PROOF_REGISTERED_NO_WHNF_NO_ISDEFEQ"

end ReaderVertexNatAST
