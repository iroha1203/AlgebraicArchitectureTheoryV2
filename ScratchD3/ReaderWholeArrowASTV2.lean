import ScratchD3.ExecutionRootV16
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals
import Formal.SHIGURE.Part3.SemanticChanges.TheoryRowsReindex

/-! # Actual CAN-1 records in the ordinary polynomial Execution category

The independent original semantic records and their whole native comparisons
are read through the genuine ordinary Execution diagram. Every generator H
remains an arbitrary primitive-preserving linear change. CAN-1's equivalence
acts on the record category, without asserting an equivalence of the ambient
ordinary category or dropping original parameters, fixed data and units.
-/

universe u v w c hc
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

section AbstractPathComparison
variable {Q : Type v} [Quiver.{w} Q] {C : Type c} [Category.{hc} C]
  (F G : Paths Q ⥤ C) (components : ∀ q, F.obj q ≅ G.obj q)

/-- Naturality on the original generators extends to all ordinary paths.
The induction is entirely on abstract functors and component isomorphisms. -/
private theorem pathComparison_naturality
    (generators : ∀ {a b : Q} (e : a ⟶ b),
      F.map e.toPath ≫ (components b).hom = (components a).hom ≫ G.map e.toPath)
    {a b : Paths Q} (p : a ⟶ b) :
    F.map p ≫ (components b).hom = (components a).hom ≫ G.map p := by
  apply Paths.induction (P := fun {a b} p =>
    F.map p ≫ (components b).hom = (components a).hom ≫ G.map p) ?_ ?_ p
  · intro q
    change F.map (𝟙 ((Paths.of Q).obj q)) ≫ (components q).hom =
      (components q).hom ≫ G.map (𝟙 ((Paths.of Q).obj q))
    calc
      F.map (𝟙 ((Paths.of Q).obj q)) ≫ (components q).hom =
          (𝟙 _) ≫ (components q).hom :=
        congrArg (fun f => f ≫ (components q).hom) (F.map_id ((Paths.of Q).obj q))
      _ = (components q).hom := Category.id_comp _
      _ = (components q).hom ≫ (𝟙 _) := (Category.comp_id _).symm
      _ = (components q).hom ≫ G.map (𝟙 ((Paths.of Q).obj q)) :=
        congrArg (fun f => (components q).hom ≫ f) (G.map_id ((Paths.of Q).obj q)).symm
  · intro a b d p e ih
    have ih' : F.map p ≫ (components b).hom = (components a).hom ≫ G.map p := ih
    change F.map (p ≫ e.toPath) ≫ (components d).hom =
      (components a).hom ≫ G.map (p ≫ e.toPath)
    rw [Functor.map_comp, Functor.map_comp, Category.assoc,
      generators e, ← Category.assoc, ih', Category.assoc]

/-- Shared vertex isomorphisms and the original generator squares produce
one natural isomorphism on the entire ordinary path diagram. -/
private def pathComparisonOfGenerators
    (generators : ∀ {a b : Q} (e : a ⟶ b),
      F.map e.toPath ≫ (components b).hom = (components a).hom ≫ G.map e.toPath) : F ≅ G :=
  NatIso.ofComponents components (pathComparison_naturality F G components generators)

end AbstractPathComparison

section AbstractNativeComparison
universe n hn z hz
variable {N : Type n} [Category.{hn} N] (F : TheorySemantics.{n,hn,z,hz} N)

/-- Read the existing complete comparison theorem before substituting any
actual polynomial model, endpoint or original whole comparison. -/
private theorem nativeComparisonSquare_readout
    {X₀ X₁ Y₀ Y₁ : TotalCategory F} {h : X₀ ⟶ X₁} {h' : Y₀ ⟶ Y₁}
    (comparison : TotalComparison F h h') :
    comparison.val.source.toHom ≫ h' = h ≫ comparison.val.target.toHom :=
  (comparison.val.square_iff h h').1 comparison.property

/-- Replace both complete comparison endpoints while the category,
arrows, comparison and replacement arrows are all independent variables.
The actual model application contains no endpoint equality recursor. -/
private theorem nativeComparisonSquare_withEndpoints
    {X₀ X₁ Y₀ Y₁ : TotalCategory F} {h : X₀ ⟶ X₁} {h' : Y₀ ⟶ Y₁}
    (comparison : TotalComparison F h h') (source : X₀ ⟶ Y₀) (target : X₁ ⟶ Y₁)
    (sourceReadout : comparison.val.source.toHom = source)
    (targetReadout : comparison.val.target.toHom = target) :
    source ≫ h' = h ≫ target := by
  have square := nativeComparisonSquare_readout F comparison
  rw [sourceReadout, targetReadout] at square
  exact square

/-- The existing fiber inclusion reads the same native endpoint with its
original mapId inverse. This equality is proved on abstract native fibers. -/
private theorem nativeIncludedEndpoint_hom (X : N)
    {A B : F.obj (.mk (Opposite.op X))} (a : A ≅ B) :
    (show TotalEndpointIso F (⟨X, A⟩ : TotalCategory F) ⟨X, B⟩ from
      ⟨Iso.refl X, a ≪≫ (Cat.Hom.toNatIso (F.mapId (.mk (Opposite.op X)))).symm.app B⟩).toHom =
        (Pseudofunctor.CoGrothendieck.ι F X).map a.hom := rfl

end AbstractNativeComparison

section OriginalRecordReader
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The original polynomial signature has no relational primitives. -/
private local instance polynomialExecutionRelEmpty (v : P.shape.Vertex) :
    IsEmpty (P.theory v).signature.Rel := P.relationEmpty v

/-- The original polynomial signature has no partial primitives. -/
private local instance polynomialExecutionPartialEmpty (v : P.shape.Vertex) :
    IsEmpty (P.theory v).signature.Partial := P.partialEmpty v

/-- Use the existing actual natural-model category at the original vertex,
with its two original empty-primitive dictionaries made explicit. -/
private local instance polynomialExecutionModelCategory (v : P.shape.Vertex) :
    Category.{u+1,u+1} (NaturalModels R (P.theory v)) :=
  @NaturalModels.instCategory R inferInstance (P.theory v)
    (polynomialExecutionRelEmpty P v) (polynomialExecutionPartialEmpty P v)

/-- Every original whole comparison has its actual native component in
the original model category at each vertex. -/
private def polynomialExecutionVertexModel (v : P.shape.Vertex) :
    SemanticDiagram P R ⥤ NaturalModels R (P.theory v) where
  obj D := ⟨P.rank v, D.models v⟩
  map a := (PolynomialTotalTerminals.naturalModelCategoryIso (a.vertexIso v)).hom
  map_id D := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    rfl
  map_comp a b := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    rfl

/-- Keep the owning main whole-model object as the literal object field,
while retaining the same original native vertex map and its actual eta.
The existing generic pointwise-HEq constructor transports only the functor
laws from the native composite; its data contains no composite object projection. -/
private def polynomialExecutionVertexTotal (v : P.shape.Vertex) :
    SemanticDiagram P R ⥤ TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R) :=
  functorOfPointwiseHEq
    (polynomialExecutionVertexModel P v ⋙ Pseudofunctor.CoGrothendieck.ι
      (PolynomialTotalTerminals.polynomialTotalSemantics R)
      (PolynomialTotalTerminals.diagramPolynomialTheory P v))
    (fun D => PolynomialTotalTerminals.diagramTotalModel D v)
    (fun {_ _} a => (Pseudofunctor.CoGrothendieck.ι
      (PolynomialTotalTerminals.polynomialTotalSemantics R)
      (PolynomialTotalTerminals.diagramPolynomialTheory P v)).map
        (PolynomialTotalTerminals.naturalModelCategoryIso (a.vertexIso v)).hom)
    (fun _ => rfl) (fun {_ _} _ => HEq.rfl)

/-- The original comparison's source endpoint is the same original native
vertex map. The abstract inclusion readout prevents actual eta expansion. -/
private theorem polynomialExecution_comparison_source {D E : SemanticDiagram P R}
    (a : D ⟶ E) (e : P.shape.Edge) :
    (PolynomialTotalTerminals.diagramTotalComparison a e).val.source.toHom =
      (polynomialExecutionVertexTotal P e.1).map a :=
  nativeIncludedEndpoint_hom (PolynomialTotalTerminals.polynomialTotalSemantics R)
    (PolynomialTotalTerminals.diagramPolynomialTheory P e.1)
    (PolynomialTotalTerminals.naturalModelCategoryIso (a.vertexIso e.1))

/-- The target endpoint uses the same shared native vertex isomorphism
at every incident edge, read by the same abstract inclusion lemma. -/
private theorem polynomialExecution_comparison_target {D E : SemanticDiagram P R}
    (a : D ⟶ E) (e : P.shape.Edge) :
    (PolynomialTotalTerminals.diagramTotalComparison a e).val.target.toHom =
      (polynomialExecutionVertexTotal P e.2.1).map a :=
  nativeIncludedEndpoint_hom (PolynomialTotalTerminals.polynomialTotalSemantics R)
    (PolynomialTotalTerminals.diagramPolynomialTheory P e.2.1)
    (PolynomialTotalTerminals.naturalModelCategoryIso (a.vertexIso e.2.1))

/-- The two native generator constructors read the same original raw H.
The whole-arrow identification is proved on one original edge, before any
composition or comparison square contains either arrow head. -/
private theorem polynomialExecution_original_generator (D : SemanticDiagram P R) (e : P.shape.Edge) :
    polynomialNativeTotalH (T := PolynomialTotalTerminals.diagramPolynomialTheory P e.1)
      (W := PolynomialTotalTerminals.diagramPolynomialTheory P e.2.1)
      (P.interpretation e) (D.edge e) = PolynomialTotalTerminals.diagramTotalChange D e := rfl

/-- Diagnostic-only original generator-square target. No proof of the
actual square is registered by this definition or the metadata command. -/
private def diagnosticPolynomialExecutionGeneratorSquareTarget
    {D E : SemanticDiagram P R} (a : D ⟶ E) (e : P.shape.Edge) : Prop :=
  (polynomialExecutionVertexTotal P e.1).map a ≫
      PolynomialTotalTerminals.diagramTotalChange E e =
    PolynomialTotalTerminals.diagramTotalChange D e ≫
      (polynomialExecutionVertexTotal P e.2.1).map a

end OriginalRecordReader
end SHIGURE.ConstrainedChanges
end

namespace ReaderWholeArrowAST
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
      let .const name levels := expression.getAppFn | Lean.throwError "READER_WHOLE_AST owner head"
      let info ← Lean.getConstInfo name
      let some value := info.value? | Lean.throwError "READER_WHOLE_AST no owner value"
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
          let some value := info.value? | Lean.throwError "READER_WHOLE_AST missing thin constructor"
          safeHead allowed fuel ((value.instantiateLevelParams info.levelParams levels).beta expression.getAppArgs)
        else pure expression
      | _ => pure expression

/-- Diagnostic-only literal constructor field selection, checked against
Lean's projection metadata. It never unfolds an arbitrary major premise. -/
private def safeDataProjection (allowed : Array Lean.Name) (fuel : Nat)
    (expression : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let projectionNames := #[``CategoryTheory.Functor.obj, ``CategoryTheory.Functor.map,
    ``CategoryTheory.Category.toCategoryStruct]
  match expression.consumeMData with
  | .proj structureName field major =>
    if !((structureName == ``CategoryTheory.Functor && field < 2) ||
        (structureName == ``CategoryTheory.Category && field == 0)) then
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
  let diagnostics := Lean.Kernel.getDiagnostics (← Lean.getEnv)
  let stamp ← IO.monoMsNow
  IO.eprintln s!"READER_WHOLE_AST PREFIX_JOINED ms={stamp} enabled={diagnostics.enabled}"
  let component ← Lean.resolveGlobalConstNoOverloadCore
    `SHIGURE.ConstrainedChanges.nativeComparisonSquare_withEndpoints
  let vertexOwner ← Lean.resolveGlobalConstNoOverloadCore
    `SHIGURE.ConstrainedChanges.polynomialExecutionVertexTotal
  let target ← Lean.resolveGlobalConstNoOverloadCore
    `SHIGURE.ConstrainedChanges.diagnosticPolynomialExecutionGeneratorSquareTarget
  let thinCtor ← Lean.resolveGlobalConstNoOverloadCore
    `SHIGURE.SemanticChanges.functorOfPointwiseHEq
  let categoryData ← Lean.resolveGlobalConstNoOverloadCore
    `CategoryTheory.Pseudofunctor.CoGrothendieck.category
  let thinData := #[vertexOwner, thinCtor]
  let thinAndCategoryData := thinData.push categoryData
  IO.eprintln s!"READER_WHOLE_AST THIN_DELTA_WHITELIST={thinData} CATEGORY_DATA_ONLY={categoryData} NO_FAMILY_OR_NATIVE_MODEL_DELTA"
  let sourceReadout ← Lean.resolveGlobalConstNoOverloadCore
    `SHIGURE.ConstrainedChanges.polynomialExecution_comparison_source
  let targetReadout ← Lean.resolveGlobalConstNoOverloadCore
    `SHIGURE.ConstrainedChanges.polynomialExecution_comparison_target
  for root in [component, vertexOwner, target, sourceReadout, targetReadout] do
    let info ← Lean.getConstInfo root
    let some value := info.value? | Lean.throwError "READER_WHOLE_AST missing value {root}"
    for expression in [info.type, value] do
      if expression.hasExprMVar || expression.hasLevelMVar || expression.hasFVar || expression.hasSorry then
        Lean.throwError "READER_WHOLE_AST unresolved/placeholder prefix {root}"
    IO.eprintln s!"READER_WHOLE_AST CONSTANT_GUARD {root} CLEAN"
  let targetInfo ← Lean.getConstInfo target
  let componentInfo ← Lean.getConstInfo component
  let some targetValue := targetInfo.value? | Lean.throwError "READER_WHOLE_AST no target value"
  Lean.Meta.forallTelescope targetInfo.type fun piArgs _ => do
    let targetProp := targetValue.beta piArgs
    let actualSourceText : String := "SHIGURE.ConstrainedChanges.nativeComparisonSquare_withEndpoints\n  (SHIGURE.ConstrainedChanges.PolynomialTotalTerminals.polynomialTotalSemantics R)\n  (h := SHIGURE.ConstrainedChanges.PolynomialTotalTerminals.diagramTotalChange D e)\n  (h' := SHIGURE.ConstrainedChanges.PolynomialTotalTerminals.diagramTotalChange E e)\n  (SHIGURE.ConstrainedChanges.PolynomialTotalTerminals.diagramTotalComparison a e)\n  ((SHIGURE.ConstrainedChanges.polynomialExecutionVertexTotal P e.1).map a)\n  ((SHIGURE.ConstrainedChanges.polynomialExecutionVertexTotal P e.2.1).map a)\n  (SHIGURE.ConstrainedChanges.polynomialExecution_comparison_source P a e)\n  (SHIGURE.ConstrainedChanges.polynomialExecution_comparison_target P a e)"
    let .ok termSyntax := Lean.Parser.runParserCategory (← Lean.getEnv) `term actualSourceText
      | Lean.throwError "READER_WHOLE_AST parse original generic application"
    let actualProof ← Lean.Elab.Term.withoutErrToSorry
      (Lean.Elab.Term.elabTerm termSyntax none)
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let actualProof ← Lean.instantiateMVars actualProof
    let resultProp ← Lean.instantiateMVars (← Lean.Meta.inferType actualProof)
    for expression in [actualProof, resultProp, targetProp] do
      if expression.hasExprMVar || expression.hasLevelMVar || expression.hasSorry then
        Lean.throwError "READER_WHOLE_AST unresolved actual application/type/target"
    let some componentCall := findCall 32 component actualProof
      | Lean.throwError "READER_WHOLE_AST generic application head not found"
    let .const _ levels := componentCall.getAppFn
      | Lean.throwError "READER_WHOLE_AST invalid actual component head"
    IO.eprintln s!"READER_WHOLE_AST LEVEL_SLOTS={componentInfo.levelParams} ACTUAL_LEVELS={levels} NORMALIZED_LEVELS={levels.map Lean.Level.normalize}"
    let arguments := componentCall.getAppArgs
    let mut signature := componentInfo.type.instantiateLevelParams componentInfo.levelParams levels
    for index in [:arguments.size] do
      let argument := arguments[index]!
      match signature.consumeMData with
      | .forallE binder domain body _ =>
        let argumentType ← Lean.Meta.inferType argument
        let left ← safeNormalize thinAndCategoryData 128 argumentType
        let right ← safeNormalize thinAndCategoryData 128 domain
        IO.eprintln s!"READER_WHOLE_AST ARG{index}/{binder} HEAD={node argument} TYPE_HEAD={node left} DOMAIN_HEAD={node right} TYPE_IDENTICAL={left == right} FIRST={firstDiff 512 "domain" left right}"
        signature := body.instantiate1 argument
      | _ => Lean.throwError "READER_WHOLE_AST generic signature exhausted"
    if !targetProp.getAppFn.isConstOf ``Eq || !resultProp.getAppFn.isConstOf ``Eq then
      Lean.throwError "READER_WHOLE_AST expected homogeneous equality"
    let expectedArgs := targetProp.getAppArgs
    let actualArgs := resultProp.getAppArgs
    if expectedArgs.size != 3 || actualArgs.size != 3 then
      Lean.throwError "READER_WHOLE_AST equality arity"
    for mode in [:3] do
      let label := if mode == 0 then "RAW_BETA_ZETA_LEVEL" else
        if mode == 1 then "SAFE_FUNCTOR_DATA_LEVEL" else "SAFE_FUNCTOR_AND_CATEGORY_DATA_LEVEL"
      for index in [:3] do
        let left ← if mode == 0 then rawNormalize `ReaderWholeArrowAST.noDelta 256 expectedArgs[index]!
          else safeNormalize (if mode == 1 then thinData else thinAndCategoryData) 256 expectedArgs[index]!
        let right ← if mode == 0 then rawNormalize `ReaderWholeArrowAST.noDelta 256 actualArgs[index]!
          else safeNormalize (if mode == 1 then thinData else thinAndCategoryData) 256 actualArgs[index]!
        IO.eprintln s!"READER_WHOLE_AST {label} EQARG{index} LEFT_HEAD={node left} RIGHT_HEAD={node right} DEPTH={left.approxDepth}/{right.approxDepth} SAMPLED_NODES_DEPTH8={sampleNodes 8 left}/{sampleNodes 8 right} IDENTICAL={left == right} FIRST={firstDiff 1024 "eqarg" left right}"
  IO.eprintln "READER_WHOLE_AST END PURE_AST_NO_ISDEFEQ_NO_WHNF_NO_ACTUAL_PROOF_REGISTRATION"

end ReaderWholeArrowAST
