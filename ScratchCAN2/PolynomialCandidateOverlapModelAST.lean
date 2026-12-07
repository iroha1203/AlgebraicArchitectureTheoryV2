import Lean
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalPointModels
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramRuleTransport

/-! # Original Pi GL comparisons on arbitrary scheme overlaps

An original coordinate point is realized on its own spectrum. On an
arbitrary overlap, the Gamma-Spec adjunction supplies the original
coefficient maps. The supplied original GL matrices compare the coefficient
changes of those two points. Existing spectrum classification constructs
the lawful endpoint, which is pulled back and transported to the two
original scheme pullbacks. No descended object, overlap endpoint or new
primitive preservation proof is an input.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePairwiseFrames
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open RealizationFamilies

variable {X Y : Scheme.{u}} {sig : Signature.{u}}
  (rank : sig.SortType → ℕ)
  (E F : sig.SortType → X.Modules)
  (source : ∀ s, Marked.freeModuleSheaf X (rank s) ≅ E s)
  (target : ∀ s, Marked.freeModuleSheaf X (rank s) ≅ F s)

/-- Reconstructing the original GL after coefficient pullback is the actual
pullback of the same carrier isomorphism in the canonical pulled frames. -/
theorem framedGL_pullback (f : Y ⟶ X)
    (G : PolynomialBasisFamily Γ(X, ⊤) rank) (s : sig.SortType) :
    ((freeChartCarrierIsoBasisEquiv (X := Y) rank
      (fun s => (Scheme.Modules.pullback f).obj (E s))
      (fun s => (Scheme.Modules.pullback f).obj (F s))
      (canonicalPulledFrame rank E source f)
      (canonicalPulledFrame rank F target f)).symm
        (PolynomialBasisFamily.mapRing f.appTop.hom G) s).hom =
      (Scheme.Modules.pullback f).map
        (((freeChartCarrierIsoBasisEquiv rank E F source target).symm G s).hom) := by
  have automorphism := congrFun (polynomialBasisSheafAutomorphism_pullback f rank G) s
  change ((canonicalPulledFrame rank E source f s).symm ≪≫
    polynomialBasisSheafAutomorphismMulEquiv Y rank
      (PolynomialBasisFamily.mapRing f.appTop.hom G) s ≪≫
        canonicalPulledFrame rank F target f s).hom =
      (Scheme.Modules.pullback f).map
        (((source s).symm ≪≫ polynomialBasisSheafAutomorphismMulEquiv X rank G s ≪≫ target s).hom)
  rw [automorphism]
  simp only [canonicalPulledFrame, RealizationFamilies.Quotient.freeSheafAutomorphismPullback,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- Successive canonical frames agree with the original composite frame
through the actual module pullback composition isomorphism. -/
theorem pulledFrame_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (s : sig.SortType) :
    canonicalPulledFrame rank
        (fun t => (Scheme.Modules.pullback f).obj (E t))
        (canonicalPulledFrame rank E source f) g s ≪≫
      (Scheme.Modules.pullbackComp g f).app (E s) =
        canonicalPulledFrame rank E source (g ≫ f) s := by
  apply Iso.ext
  have natural := (Scheme.Modules.pullbackComp g f).hom.naturality (source s).hom
  change (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (source s).hom) ≫
      (Scheme.Modules.pullbackComp g f).hom.app (E s) =
    (Scheme.Modules.pullbackComp g f).hom.app (Marked.freeModuleSheaf X (rank s)) ≫
      (Scheme.Modules.pullback (g ≫ f)).map (source s).hom at natural
  simp only [canonicalPulledFrame, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp, Iso.app_hom, Category.assoc]
  rw [natural]
  have free := freeModuleSheafPullbackIso_inv_comp f g (rank s)
  simpa only [Category.assoc] using
    congrArg (fun h => h ≫ (Scheme.Modules.pullback (g ≫ f)).map (source s).hom) free

end SHIGURE.ConstrainedChanges.PolynomialCandidatePairwiseFrames

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal

/-- Equality of the two whole native models transports their lawful GL
isomorphism while retaining its original forward and inverse state families. -/
private def transportNativeIso
    {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {A A' B B' : NaturalModel R T rank}
    (ha : A = A') (hb : B = B') (c : NaturalLinearModelIso A' B') :
    NaturalLinearModelIso A B := by
  cases ha
  cases hb
  exact c

/-- Transporting the original model equalities preserves both whole
native state families before any concrete vertex is substituted. -/
private theorem transportNativeIso_state
    {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {A A' B B' : NaturalModel R T rank}
    (ha : A = A') (hb : B = B') (c : NaturalLinearModelIso A' B') :
    (transportNativeIso ha hb c).toNaturalLinearStateIso = c.toNaturalLinearStateIso := by
  cases ha
  cases hb
  rfl

/-- The existing full endpoint classifier reconstructs exactly the native
GL carrier family, with arbitrary independent models and frames. -/
private theorem nativeEndpoint_carrier
    {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (d e : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
    (B : SheafPolynomialModel (Spec (.of R)) T rank e.toSheaf)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ B.str.carrier s)
    (c : NaturalLinearModelIso
      (SheafPolynomialModel.toSpecNaturalModel d A a)
      (SheafPolynomialModel.toSpecNaturalModel e B b)) :
    ((specFreeChartEndpointIsoEquiv d e A B a b).symm c).onSort =
      (specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier a b).symm
        c.toNaturalLinearStateIso.toBasisFamily := rfl

/-- Whole model equality transports the same actual pullback object;
its source morphism equality is the original scheme equation. -/
private def modelPullbackCongr
    {X Y : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) {f g : Y ⟶ X} (same : f = g) :
    A.pullback f ≅ A.pullback g :=
  eqToIso (congrArg (fun h : Y ⟶ X => A.pullback h) same)

/-- Equal original scheme maps induce the ordinary module pullback
congruence on every carrier of the same whole model. -/
private theorem modelPullbackCongr_carrier
    {X Y : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) {f g : Y ⟶ X} (same : f = g)
    (s : T.signature.SortType) :
    (sheafPolynomialCarrier s).mapIso (modelPullbackCongr A same) =
      (Scheme.Modules.pullbackCongr same).app (A.str.carrier s) := by
  cases same
  apply Iso.ext
  rfl

/-- The model composition isomorphism retains the actual ordinary
module pullback comparison on the same independent carrier. -/
private theorem modelPullbackComp_carrier
    {X Y Z : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) (f : Y ⟶ X) (g : Z ⟶ Y)
    (s : T.signature.SortType) :
    (sheafPolynomialCarrier s).mapIso (A.pullbackCompIso f g) =
      (Scheme.Modules.pullbackComp g f).app (A.str.carrier s) := by
  apply Iso.ext
  exact A.pullbackCompIso_hom_onSort f g s

/-- The Gamma-Spec unit factors every original map to an affine spectrum
through its original global-section ring map. -/
theorem originalAffineFactor {Y : Scheme.{u}} {R : CommRingCat.{u}}
    (p : Y ⟶ Spec R) :
    Y.toSpecΓ ≫ Spec.map (SHIGURE.specGlobalHom p) = p := by
  change (ΓSpec.adjunction.homEquiv Y (op R)) (SHIGURE.specGlobalHom p).op = p
  exact SHIGURE.specGlobalHom.symm_apply_apply p

/-- Equal original scheme maps transport the canonical free frame
through the same ordinary module pullback congruence. -/
private theorem pulledFrame_congr
    {X Y : Scheme.{u}} {sig : Signature.{u}} (rank : sig.SortType → ℕ)
    (E : sig.SortType → X.Modules)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s)
    {f g : Y ⟶ X} (same : f = g) (s : sig.SortType) :
    canonicalPulledFrame rank E a f s ≪≫
        (Scheme.Modules.pullbackCongr same).app (E s) =
      canonicalPulledFrame rank E a g s := by
  cases same
  apply Iso.ext
  change (canonicalPulledFrame rank E a f s).hom ≫ 𝟙 _ =
    (canonicalPulledFrame rank E a f s).hom
  exact Category.comp_id _

/-- A specified Gamma-Spec factorization transports the two-step free
frame using its actual coefficient map. The original scheme equality is
consumed before specializing to any whole polynomial model. -/
private theorem factorFrame
    {R : Type u} [CommRing R] {Y : Scheme.{u}} {sig : Signature.{u}}
    (rank : sig.SortType → ℕ) (E : sig.SortType → (Spec (.of R)).Modules)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s)
    (f : R →+* Γ(Y, ⊤)) (p : Y ⟶ Spec (.of R))
    (same : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) = p) (s : sig.SortType) :
    canonicalPulledFrame rank E a p s =
      canonicalPulledFrame rank
          (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f))).obj (E t))
          (canonicalPulledFrame rank E a (Spec.map (CommRingCat.ofHom f))) Y.toSpecΓ s ≪≫
        (Scheme.Modules.pullbackComp Y.toSpecΓ (Spec.map (CommRingCat.ofHom f))).app (E s) ≪≫
          (Scheme.Modules.pullbackCongr same).app (E s) := by
  have combined := PolynomialCandidatePairwiseFrames.pulledFrame_comp rank E a
    (Spec.map (CommRingCat.ofHom f)) Y.toSpecΓ s
  have identified := pulledFrame_congr rank E a same s
  exact identified.symm.trans (by
    simpa only [Iso.trans_assoc] using congrArg
      (fun e => e ≪≫ (Scheme.Modules.pullbackCongr same).app (E s)) combined.symm)

/-- Pulling the scalar-normalized original GL along the Gamma-Spec unit
returns the original global-section matrix, including rank zero. -/
private theorem gammaBasis_cancel {Y : Scheme.{u}} {sig : Signature.{u}}
    (rank : sig.SortType → ℕ) (G : PolynomialBasisFamily Γ(Y, ⊤) rank) :
    PolynomialBasisFamily.mapRing Y.toSpecΓ.appTop.hom
      (PolynomialBasisFamily.mapRing
        (Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.symm.toRingHom G) = G := by
  funext s
  apply Units.ext
  funext i j
  change Y.toSpecΓ.appTop.hom
    ((Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.symm (G s i j)) = G s i j
  rw [Scheme.toSpecΓ_appTop]
  exact (Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.apply_symm_apply _

/-- Scalar-normalized GL reconstruction commutes with the two original
Gamma-Spec factorizations, for independent module carriers and frames.
All frame algebra is checked before a polynomial model is substituted. -/
private theorem factorizedCarrierGL
    {R S : Type u} [CommRing R] [CommRing S]
    {Y : Scheme.{u}} {sig : Signature.{u}} (rank : sig.SortType → ℕ)
    (E : sig.SortType → (Spec (.of R)).Modules)
    (F : sig.SortType → (Spec (.of S)).Modules)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of S)) (rank s) ≅ F s)
    (f : R →+* Γ(Y, ⊤)) (g : S →+* Γ(Y, ⊤))
    (p : Y ⟶ Spec (.of R)) (q : Y ⟶ Spec (.of S))
    (hp : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) = p)
    (hq : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g) = q)
    (G : PolynomialBasisFamily Γ(Y, ⊤) rank) (s : sig.SortType) :
    ((Scheme.Modules.pullbackCongr hp).app (E s)).inv ≫
      ((Scheme.Modules.pullbackComp Y.toSpecΓ (Spec.map (CommRingCat.ofHom f))).app (E s)).inv ≫
      (Scheme.Modules.pullback Y.toSpecΓ).map
        (((specFreeChartCarrierIsoBasisEquiv (R := Γ(Y, ⊤)) rank
          (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f))).obj (E t))
          (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom g))).obj (F t))
          (canonicalPulledFrame rank E a (Spec.map (CommRingCat.ofHom f)))
          (canonicalPulledFrame rank F b (Spec.map (CommRingCat.ofHom g)))).symm G s).hom) ≫
      ((Scheme.Modules.pullbackComp Y.toSpecΓ (Spec.map (CommRingCat.ofHom g))).app (F s)).hom ≫
      ((Scheme.Modules.pullbackCongr hq).app (F s)).hom =
        (canonicalPulledFrame rank E a p s).inv ≫
          (polynomialBasisSheafAutomorphismMulEquiv Y rank G s).hom ≫
          (canonicalPulledFrame rank F b q s).hom := by
  let af := canonicalPulledFrame rank E a (Spec.map (CommRingCat.ofHom f))
  let bg := canonicalPulledFrame rank F b (Spec.map (CommRingCat.ofHom g))
  let H := PolynomialBasisFamily.mapRing
    (Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.symm.toRingHom G
  have pulled := PolynomialCandidatePairwiseFrames.framedGL_pullback rank
    (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f))).obj (E t))
    (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom g))).obj (F t))
    af bg Y.toSpecΓ H s
  change _ = (Scheme.Modules.pullback Y.toSpecΓ).map
    (((specFreeChartCarrierIsoBasisEquiv (R := Γ(Y, ⊤)) rank
      (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f))).obj (E t))
      (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom g))).obj (F t))
      af bg).symm G s).hom) at pulled
  have normalized := gammaBasis_cancel (Y := Y) rank G
  have source := factorFrame rank E a f p hp s
  have target := factorFrame rank F b g q hq s
  rw [← pulled, normalized]
  rw [source, target]
  simp only [freeChartCarrierIsoBasisEquiv, Equiv.coe_fn_symm_mk,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, af, bg]


end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
end


namespace OverlapModelAST
open Lean Meta Elab Tactic

structure Budget where
  remaining : Nat := 80000
  incomplete : Bool := false
  cache : Std.HashMap Expr Expr := {}

/-- Only selected data fields may be turned into kernel projections. -/
def selectors : List Name := [
  `SHIGURE.PolynomialRealizations.SheafPolynomialModel.str,
  `SHIGURE.PolynomialRealizations.SheafPolynomialStructure.carrier,
  `CategoryTheory.Functor.obj, `CategoryTheory.Functor.map,
  `CategoryTheory.Iso.hom, `CategoryTheory.Iso.inv]

/-- These constructors may be exposed only on a demanded projection spine. -/
def constructors : List Name := [
  `SHIGURE.PolynomialRealizations.SheafPolynomialModel.pullback,
  `SHIGURE.PolynomialRealizations.SheafPolynomialStructure.pullback]

def projectionView (env : Environment) (e : Expr) : Option Expr := do
  let .const n _ := e.getAppFn | none
  if !selectors.contains n then none else do
    let p ← env.getProjectionFnInfo? n
    let .ctorInfo ci ← env.find? p.ctorName | none
    let args := e.getAppArgs
    if p.numParams >= args.size then none else
      some (mkAppN (.proj ci.induct p.i args[p.numParams]!)
        (args.extract (p.numParams + 1) args.size))

/-- No whnf, defeq search or proof-field evaluation. -/
def expose (env : Environment) (lctx : LocalContext) : Nat → Expr → Expr
  | 0, e => e
  | fuel+1, raw => Id.run do
    let e := raw.consumeMData
    if let some p := projectionView env e then return expose env lctx fuel p
    if let .const n ls := e.getAppFn then
      if constructors.contains n then
        if let some ci := env.find? n then
          if let some v := ci.value? then
            return expose env lctx fuel ((v.instantiateLevelParams ci.levelParams ls).beta e.getAppArgs)
    match e with
    | .fvar id =>
      if let some d := lctx.find? id then
        if let some v := d.value? (allowNondep := true) then return expose env lctx fuel v
      return e
    | .letE _ _ v b _ => return expose env lctx fuel (b.instantiate1 v)
    | .app f a =>
      let f := expose env lctx fuel f
      if let .lam _ _ b _ := f then return expose env lctx fuel (b.instantiate1 a)
      return .app f a
    | .proj n i m =>
      let m := expose env lctx fuel m
      if let .const ctor _ := m.getAppFn then
        if let some (.ctorInfo ci) := env.find? ctor then
          if ci.induct == n then
            let args := m.getAppArgs
            if ci.numParams+i < args.size then return expose env lctx fuel args[ci.numParams+i]!
      return .proj n i m
    | _ => return e

def normalize (dataOnly : Bool) (env : Environment) (lctx : LocalContext) :
    Nat → Expr → StateM Budget Expr
  | 0, e => do
    modify fun s => {s with incomplete := true}
    return e
  | fuel+1, raw => do
    if let some old := (← get).cache[raw]? then return old
    if (← get).remaining == 0 then
      modify fun s => {s with incomplete := true}
      return raw
    modify fun s => {s with remaining := s.remaining - 1}
    let recu := normalize dataOnly env lctx fuel
    let e := raw.consumeMData
    let out ← match e with
      | .fvar id =>
        match lctx.find? id with
        | some d => match d.value? (allowNondep := true) with
          | some v => recu v
          | none => pure e
        | none => pure e
      | .letE _ _ v b _ => recu (b.instantiate1 v)
      | .const n ls => pure (.const n (ls.map Level.normalize))
      | .sort l => pure (.sort l.normalize)
      | .app f a => do
        if dataOnly && (projectionView env e).isSome then
          let selected := expose env lctx 64 e
          if selected != e then return ← recu selected
        let f ← recu f
        let a ← recu a
        let rebuilt := mkApp f a
        let beta := rebuilt.headBeta
        if beta == rebuilt then pure rebuilt else recu beta
      | .lam _ d b bi => return (Expr.lam .anonymous (← recu d) (← recu b) bi).eta
      | .forallE _ d b bi => return .forallE .anonymous (← recu d) (← recu b) bi
      | .proj n i m => do
        if dataOnly then
          let selected := expose env lctx 64 e
          if selected != e then return ← recu selected
        return .proj n i (← recu m)
      | _ => pure e
    modify fun s => {s with cache := s.cache.insert raw out}
    return out

def brief (lctx : LocalContext) (e : Expr) : String :=
  match e.consumeMData with
  | .fvar id => match lctx.find? id with
    | some d => s!"fvar:{d.userName}:{id.name}"
    | none => s!"fvar:{id.name}"
  | .const n us => s!"const:{n}/levels={reprStr us}"
  | .bvar i => s!"bvar:{i}"
  | .sort l => s!"sort:{reprStr l}"
  | .app .. => s!"app:{e.getAppFn.constName?}/argc={e.getAppArgs.size}/hash={e.hash}"
  | .proj n i _ => s!"proj:{n}.{i}"
  | .mvar id => s!"mvar:{id.name}"
  | .lam .. => "lambda"
  | .forallE .. => "forall"
  | .letE .. => "let"
  | .lit l => s!"literal:{reprStr l}"
  | .mdata .. => "metadata"

def differences (lctx : LocalContext) : Nat → String → Expr → Expr → StateM (Array String) Unit
  | 0, _, _, _ => pure ()
  | fuel+1, path, a, b => do
    if a == b || (← get).size >= 24 then return
    let next := differences lctx fuel
    match a, b with
    | .app af aa, .app bf ba =>
      next (path++".fn") af bf
      next (path++".arg") aa ba
    | .forallE _ ad ab ai, .forallE _ bd bb bi
    | .lam _ ad ab ai, .lam _ bd bb bi =>
      if ai != bi then modify (·.push s!"{path}.binder={reprStr ai}<>{reprStr bi}")
      next (path++".domain") ad bd
      next (path++".body") ab bb
    | .proj an ai am, .proj bn bi bm =>
      if an != bn || ai != bi then modify (·.push s!"{path}: {brief lctx a} <> {brief lctx b}")
      else next (path++".major") am bm
    | _, _ => modify (·.push s!"{path}: {brief lctx a} <> {brief lctx b}")

def reportPair (env : Environment) (lctx : LocalContext) (label : String)
    (expected actual : Expr) : TermElabM Unit := do
  for stage in [false,true] do
    let (en, eb) := (normalize stage env lctx 256 expected).run {}
    let (an, ab) := (normalize stage env lctx 256 actual).run {}
    IO.eprintln s!"CAN2_MODEL_AST {label} dataProjection={stage} equal={en==an} expectedHash={en.hash} actualHash={an.hash} expectedIncomplete={eb.incomplete} actualIncomplete={ab.incomplete}"
    let ds := (differences lctx 256 label en an).run #[] |>.2
    for d in ds do IO.eprintln s!"CAN2_MODEL_AST DIFF {d}"
    let es := en.getAppArgs
    let acs := an.getAppArgs
    IO.eprintln s!"CAN2_MODEL_AST {label} expectedHead={brief lctx en} actualHead={brief lctx an}"
    for i in [:min es.size acs.size] do
      if es[i]! != acs[i]! then
        IO.eprintln s!"CAN2_MODEL_AST ARG {label}[{i}] expected={brief lctx es[i]!} actual={brief lctx acs[i]!}"

end OverlapModelAST


namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal
section GenericModelDiagnostic
variable
    {R S : Type u} [CommRing R] [CommRing S] {Y : Scheme.{u}} {V : Theory.{u}}
    [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
    {rank : V.signature.SortType → ℕ} (d e : PrimitiveDegreeBounds V.signature)
    (A : SheafPolynomialModel (Spec (.of R)) V rank d.toSheaf)
    (B : SheafPolynomialModel (Spec (.of S)) V rank e.toSheaf)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of S)) (rank s) ≅ B.str.carrier s)
    (f : R →+* Γ(Y, ⊤)) (g : S →+* Γ(Y, ⊤))
    (p : Y ⟶ Spec (.of R)) (q : Y ⟶ Spec (.of S))
    (hp : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) = p)
    (hq : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g) = q)
    (c : NaturalLinearModelIso
      (SheafPolynomialModel.toSpecNaturalModel d
        (A.pullback (Spec.map (CommRingCat.ofHom f)))
        (canonicalPulledFrame rank A.str.carrier a (Spec.map (CommRingCat.ofHom f))))
      (SheafPolynomialModel.toSpecNaturalModel e
        (B.pullback (Spec.map (CommRingCat.ofHom g)))
        (canonicalPulledFrame rank B.str.carrier b (Spec.map (CommRingCat.ofHom g)))))
    (s : V.signature.SortType)

run_cmd Lean.Elab.Command.runTermElabM fun _ => do
  let start ← IO.monoMsNow
  IO.eprintln "CAN2_MODEL_AST ENTER no_target_declaration no_expected_helper_type"
  let env ← Lean.getEnv
  let expectedSource : String := "    ((SheafPolynomialEndpointIso.conjugateByModelIso\n      (A.pullbackCompIso (Spec.map (CommRingCat.ofHom f)) Y.toSpecΓ ≪≫\n        modelPullbackCongr A hp).symm\n      (B.pullbackCompIso (Spec.map (CommRingCat.ofHom g)) Y.toSpecΓ ≪≫\n        modelPullbackCongr B hq).symm\n      (((specFreeChartEndpointIsoEquiv d e\n        (A.pullback (Spec.map (CommRingCat.ofHom f)))\n        (B.pullback (Spec.map (CommRingCat.ofHom g)))\n        (canonicalPulledFrame rank A.str.carrier a (Spec.map (CommRingCat.ofHom f)))\n        (canonicalPulledFrame rank B.str.carrier b (Spec.map (CommRingCat.ofHom g)))).symm c).pullback\n          Y.toSpecΓ)).onSort s).hom =\n      (canonicalPulledFrame rank A.str.carrier a p s).inv ≫\n        (polynomialBasisSheafAutomorphismMulEquiv Y rank\n          c.toNaturalLinearStateIso.toBasisFamily s).hom ≫\n        (canonicalPulledFrame rank B.str.carrier b q s).hom"
  let .ok expectedSyntax := Lean.Parser.runParserCategory env `term expectedSource
    | Lean.throwError "CAN2_MODEL_AST target syntax"
  let original ← Lean.Elab.Term.withoutErrToSorry
    (Lean.Elab.Term.elabTerm expectedSyntax none)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let original ← Lean.instantiateMVars original
  IO.eprintln s!"CAN2_MODEL_AST TARGET_ELAB ms={(← IO.monoMsNow)-start}"
  let goal ← Lean.Meta.mkFreshExprMVar original
  let .ok simpSyntax := Lean.Parser.runParserCategory env `tactic "simp only [SheafPolynomialEndpointIso.conjugateByModelIso_onSort,\n    SheafPolynomialEndpointIso.pullback_onSort, nativeEndpoint_carrier,\n    Functor.mapIso_trans, Functor.mapIso_symm, modelPullbackComp_carrier,\n    modelPullbackCongr_carrier, Iso.symm_symm_eq, Iso.trans_hom, Iso.trans_inv,\n    Iso.symm_hom, Interpretation.identity_onSort, Functor.mapIso_hom, Category.assoc]"
    | Lean.throwError "CAN2_MODEL_AST simp syntax"
  let goals ← Lean.Elab.Tactic.run goal.mvarId! (Lean.Elab.Tactic.evalTactic simpSyntax)
  let [g] := goals | Lean.throwError "CAN2_MODEL_AST expected exactly one simp goal"
  let expected ← Lean.instantiateMVars (← g.getType)
  IO.eprintln s!"CAN2_MODEL_AST SIMP_COMPLETE ms={(← IO.monoMsNow)-start}"
  let .ok candidateSyntax := Lean.Parser.runParserCategory env `term "factorizedCarrierGL rank A.str.carrier B.str.carrier a b f g p q hp hq c.toNaturalLinearStateIso.toBasisFamily s"
    | Lean.throwError "CAN2_MODEL_AST raw helper syntax"
  let value ← Lean.Elab.Term.withoutErrToSorry
    (Lean.Elab.Term.elabTerm candidateSyntax none)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let value ← Lean.instantiateMVars value
  let actual ← Lean.instantiateMVars (← Lean.Meta.inferType value)
  IO.eprintln s!"CAN2_MODEL_AST HELPER_INFERRED ms={(← IO.monoMsNow)-start}"
  let saved ← Lean.getLCtx
  let mut lctx := saved
  let mut unresolvedLets := 0
  for d in saved do
    if let some v := d.value? (allowNondep := true) then
      let v ← Lean.instantiateMVars v
      if v.hasExprMVar || v.hasLevelMVar then unresolvedLets := unresolvedLets+1
      lctx := lctx.modifyLocalDecl d.fvarId (fun x => x.setValue v)
  for e in [original,expected,value,actual] do
    if e.hasExprMVar || e.hasLevelMVar || e.hasSorry then
      Lean.throwError "CAN2_MODEL_AST unresolved/sorry guard; no comparison"
  if unresolvedLets != 0 then Lean.throwError "CAN2_MODEL_AST unresolved local lets"
  IO.eprintln "CAN2_MODEL_AST GUARD synthetic_synthesis_complete exprMVar0 levelMVar0 sorry0 unresolvedLocalLet0 shared_fvars"
  unless expected.isAppOfArity ``Eq 3 && actual.isAppOfArity ``Eq 3 do
    Lean.throwError "CAN2_MODEL_AST expected two literal Eq types"
  let es := expected.getAppArgs
  let acs := actual.getAppArgs
  OverlapModelAST.reportPair env lctx "Eq" expected actual
  OverlapModelAST.reportPair env lctx "Eq.carrier" es[0]! acs[0]!
  OverlapModelAST.reportPair env lctx "Eq.LHS" es[1]! acs[1]!
  OverlapModelAST.reportPair env lctx "Eq.RHS" es[2]! acs[2]!
  IO.eprintln s!"CAN2_MODEL_AST DONE ms={(← IO.monoMsNow)-start} metadata_only no_kernel_or_completion_verdict"

end GenericModelDiagnostic
end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
