import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedComparisonDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeComparisonTransport

/-! # Shared original endpoints of descended whole comparisons

Candidate only: independent original endpoint data are descended once using existing C2.
Every original edge comparison uses those same endpoints through the completed G3 mode API.
No completed square, equivalence or effectivity witness is added to the original inputs.
-/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite
open SemanticChanges PolynomialRealizations

section GeneratedEndpoint
variable {sigS sigT : Signature.{u}}
  [IsEmpty sigS.Rel] [IsEmpty sigS.Partial] [IsEmpty sigT.Rel] [IsEmpty sigT.Partial]
  {IS IT : Type u}
  (ES : IS → ActualPolynomialEquation sigS) (ET : IT → ActualPolynomialEquation sigT)
  (m : sigS.SortType → ℕ) (n : sigT.SortType → ℕ)
  (dA : SheafPolynomialDegreeBounds sigS) (dB : SheafPolynomialDegreeBounds sigT)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (DS : FppfPolynomialDescentData (equationTheory ES) m dA cover)
  (DT : FppfPolynomialDescentData (equationTheory ET) n dB cover)
  (a : Interpretation (equationTheory ES) (equationTheory ET))
  (C : ∀ r, SheafPolynomialEndpointIso a (DS.obj r) (DT.obj r))
  (compatible : PolynomialMixedCompatible ES ET m n dA dB cover DS DT a
    (fun r => (C r).toChange))

/-- Normalize a single original endpoint comparison by the two existing generated model counits. -/
def polynomialCandidateNormalizedEndpoint (r : cover.I₀) :
    SheafPolynomialEndpointIso a
      ((polynomialDescendedModel ES m dA cover DS).pullback (cover.f r))
      ((polynomialDescendedModel ET n dB cover DT).pullback (cover.f r)) :=
  (C r).conjugateByModelIso
    (polynomialDescendedLocalModelIso ES m dA cover DS r)
    (polynomialDescendedLocalModelIso ET n dB cover DT r)

/-- The normalized endpoint is the original endpoint conjugated by its two
canonical local-model comparisons. -/
theorem polynomialCandidateNormalizedEndpoint_eq_conjugate (r : cover.I₀) :
    polynomialCandidateNormalizedEndpoint ES ET m n dA dB cover DS DT a C r =
      SheafPolynomialEndpointIso.conjugateByModelIso
        (polynomialDescendedLocalModelIso ES m dA cover DS r)
        (polynomialDescendedLocalModelIso ET n dB cover DT r) (C r) := rfl

include compatible in
/-- Original endpoint transition compatibility supplies the existing canonical endpoint descent square. -/
theorem polynomialCandidateNormalizedEndpoint_compatible
    (s : sigS.SortType) {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
    (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
    (hp : p ≫ cover.f r = q) (hv : v ≫ cover.f l = q) :
    (Scheme.Modules.pullback p).map
        ((polynomialCandidateNormalizedEndpoint ES ET m n dA dB cover DS DT a C r).onSort s).hom ≫
      RealizationFamilies.canonicalModuleTransition cover
        ((polynomialDescendedModel ET n dB cover DT).str.carrier (a.onSort s))
        ((polynomialDescendedModel ET n dB cover DT).carrierRank (a.onSort s)).1.quasiCoherent q p v hp hv =
    RealizationFamilies.canonicalModuleTransition cover
        ((polynomialDescendedModel ES m dA cover DS).str.carrier s)
        ((polynomialDescendedModel ES m dA cover DS).carrierRank s).1.quasiCoherent q p v hp hv ≫
      (Scheme.Modules.pullback v).map
        ((polynomialCandidateNormalizedEndpoint ES ET m n dA dB cover DS DT a C l).onSort s).hom :=
  polynomialMixedNormalizedLocalChange_compatible ES ET m n dA dB cover DS DT a
    (fun r => (C r).toChange) compatible s q p v hp hv

/-- Descend each original endpoint once, retaining all original inverse maps and primitive graphs. -/
def polynomialCandidateDescendedEndpoint :
    SheafPolynomialEndpointIso a (polynomialDescendedModel ES m dA cover DS)
      (polynomialDescendedModel ET n dB cover DT) :=
  Classical.choose (SheafPolynomialEndpointIso.existsUnique_of_fppf a cover
    (polynomialCandidateNormalizedEndpoint ES ET m n dA dB cover DS DT a C)
    (polynomialCandidateNormalizedEndpoint_compatible ES ET m n dA dB cover DS DT a C compatible))

/-- The whole descended endpoint recovers every original normalized local isomorphism. -/
theorem polynomialCandidateDescendedEndpoint_recovers (r : cover.I₀) (s : sigS.SortType) :
    (Scheme.Modules.pullback (cover.f r)).mapIso
      ((polynomialCandidateDescendedEndpoint ES ET m n dA dB cover DS DT a C compatible).onSort s) =
      (polynomialCandidateNormalizedEndpoint ES ET m n dA dB cover DS DT a C r).onSort s :=
  (Classical.choose_spec (SheafPolynomialEndpointIso.existsUnique_of_fppf a cover
    (polynomialCandidateNormalizedEndpoint ES ET m n dA dB cover DS DT a C)
    (polynomialCandidateNormalizedEndpoint_compatible ES ET m n dA dB cover DS DT a C compatible))).1 r s

/-- Any whole endpoint with the original local recovery equals that one shared descended endpoint. -/
theorem polynomialCandidateDescendedEndpoint_unique
    (c : SheafPolynomialEndpointIso a (polynomialDescendedModel ES m dA cover DS)
      (polynomialDescendedModel ET n dB cover DT))
    (recovers : ∀ r s, (Scheme.Modules.pullback (cover.f r)).mapIso (c.onSort s) =
      (polynomialCandidateNormalizedEndpoint ES ET m n dA dB cover DS DT a C r).onSort s) :
    c = polynomialCandidateDescendedEndpoint ES ET m n dA dB cover DS DT a C compatible :=
  (Classical.choose_spec (SheafPolynomialEndpointIso.existsUnique_of_fppf a cover
    (polynomialCandidateNormalizedEndpoint ES ET m n dA dB cover DS DT a C)
    (polynomialCandidateNormalizedEndpoint_compatible ES ET m n dA dB cover DS DT a C compatible))).2 c recovers

end GeneratedEndpoint
end SHIGURE.ConstrainedChanges


namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite
open SemanticChanges PolynomialRealizations

section SharedGeneratedComparisons
variable {sigS sigT sigS' sigT' : Signature.{u}}
  [IsEmpty sigS.Rel] [IsEmpty sigS.Partial] [IsEmpty sigT.Rel] [IsEmpty sigT.Partial]
  [IsEmpty sigS'.Rel] [IsEmpty sigS'.Partial] [IsEmpty sigT'.Rel] [IsEmpty sigT'.Partial]
  {IS IT IS' IT' : Type u}
  (ES : IS → ActualPolynomialEquation sigS) (ET : IT → ActualPolynomialEquation sigT)
  (ES' : IS' → ActualPolynomialEquation sigS') (ET' : IT' → ActualPolynomialEquation sigT')
  (m : sigS.SortType → ℕ) (n : sigT.SortType → ℕ)
  (m' : sigS'.SortType → ℕ) (n' : sigT'.SortType → ℕ)
  (dA : SheafPolynomialDegreeBounds sigS) (dB : SheafPolynomialDegreeBounds sigT)
  (dA' : SheafPolynomialDegreeBounds sigS') (dB' : SheafPolynomialDegreeBounds sigT')
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (DS : FppfPolynomialDescentData (equationTheory ES) m dA cover)
  (DT : FppfPolynomialDescentData (equationTheory ET) n dB cover)
  (DS' : FppfPolynomialDescentData (equationTheory ES') m' dA' cover)
  (DT' : FppfPolynomialDescentData (equationTheory ET') n' dB' cover)
  {a : Interpretation (equationTheory ES) (equationTheory ES')}
  {b : Interpretation (equationTheory ET) (equationTheory ET')}
  (i : Interpretation (equationTheory ES) (equationTheory ET))
  (j : Interpretation (equationTheory ES') (equationTheory ET'))
  (α : equationTheory ES ≅ equationTheory ES') (β : equationTheory ET ≅ equationTheory ET')
  (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
  (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j)
  (L : ∀ r, SheafPolynomialChange i (DS.obj r) (DT.obj r))
  (M : ∀ r, SheafPolynomialChange j (DS'.obj r) (DT'.obj r))
  (compatibleL : PolynomialMixedCompatible ES ET m n dA dB cover DS DT i L)
  (compatibleM : PolynomialMixedCompatible ES' ET' m' n' dA' dB' cover DS' DT' j M)
  (C : ∀ r, SheafPolynomialChangeComparison α β ha hb (L r) (M r) q)

variable
  (compatibleSource : PolynomialMixedCompatible ES ES' m m' dA dA' cover DS DS' a
    (fun r => (C r).val.1.toChange))
  (compatibleTarget : PolynomialMixedCompatible ET ET' n n' dB dB' cover DT DT' b
    (fun r => (C r).val.2.toChange))

local notation "c₀" => polynomialMixedDescendedComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
  cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget

/-- Every incident edge's descended source comparison is the same once-generated original shared vertex endpoint. -/
theorem polynomialCandidateDescendedComparison_source_shared :
    (c₀).val.1 = polynomialCandidateDescendedEndpoint ES ES' m m' dA dA' cover DS DS' a
      (fun r => (C r).val.1) compatibleSource := by
  apply polynomialCandidateDescendedEndpoint_unique ES ES' m m' dA dA' cover DS DS' a
    (fun r => (C r).val.1) compatibleSource
  intro r s
  exact (polynomialMixedDescendedComparison_recovers ES ET ES' ET' m n m' n' dA dB dA' dB'
    cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C
    compatibleSource compatibleTarget).1 r s

/-- The target comparison is likewise the once-generated endpoint, preserving the original four independent theory/rank families. -/
theorem polynomialCandidateDescendedComparison_target_shared :
    (c₀).val.2 = polynomialCandidateDescendedEndpoint ET ET' n n' dB dB' cover DT DT' b
      (fun r => (C r).val.2) compatibleTarget := by
  apply polynomialCandidateDescendedEndpoint_unique ET ET' n n' dB dB' cover DT DT' b
    (fun r => (C r).val.2) compatibleTarget
  intro r s
  exact (polynomialMixedDescendedComparison_recovers ES ET ES' ET' m n m' n' dA dB dA' dB'
    cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C
    compatibleSource compatibleTarget).2 r s

local notation "A₀" => polynomialDescendedModel ES m dA cover DS
local notation "B₀" => polynomialDescendedModel ET n dB cover DT
local notation "A'₀" => polynomialDescendedModel ES' m' dA' cover DS'
local notation "B'₀" => polynomialDescendedModel ET' n' dB' cover DT'
local notation "H₀" => polynomialMixedDescendedChange ES ET m n dA dB cover DS DT i L compatibleL
local notation "K₀" => polynomialMixedDescendedChange ES' ET' m' n' dA' dB' cover DS' DT' j M compatibleM
local notation "s₀" => polynomialCandidateDescendedEndpoint ES ES' m m' dA dA' cover DS DS' a
  (fun r => Prod.fst (Subtype.val (C r))) compatibleSource
local notation "t₀" => polynomialCandidateDescendedEndpoint ET ET' n n' dB dB' cover DT DT' b
  (fun r => Prod.snd (Subtype.val (C r))) compatibleTarget

/-- The original full square holds on the two once-generated endpoints, with the original q and both native compositors. -/
theorem polynomialCandidateDescendedComparison_shared_square :
    SheafPolynomialRawComparisonSquare α β ha hb H₀ K₀ q (s₀, t₀) := by
  have endpoints : (c₀).val = (s₀, t₀) := Prod.ext
    (polynomialCandidateDescendedComparison_source_shared ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget)
    (polynomialCandidateDescendedComparison_target_shared ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget)
  exact endpoints ▸ (c₀).rawSquare

/-- The existing all-comparison mode equivalence uses the one shared descended source endpoint, rather than regenerating an incident-edge endpoint. -/
theorem polynomialCandidateDescendedComparison_source_shared_native :
    ((c₀).toModeComparison α β ha hb H₀ K₀ q).val.source =
      boundedModeEndpoint a α ha A₀ A'₀ s₀ :=
  congrArg (boundedModeEndpoint a α ha A₀ A'₀)
    (polynomialCandidateDescendedComparison_source_shared ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget)

/-- The same existing whole mode comparison retains the one shared target endpoint and its original inverse data. -/
theorem polynomialCandidateDescendedComparison_target_shared_native :
    ((c₀).toModeComparison α β ha hb H₀ K₀ q).val.target =
      boundedModeEndpoint b β hb B₀ B'₀ t₀ :=
  congrArg (boundedModeEndpoint b β hb B₀ B'₀)
    (polynomialCandidateDescendedComparison_target_shared ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget)

end SharedGeneratedComparisons
end SHIGURE.ConstrainedChanges
