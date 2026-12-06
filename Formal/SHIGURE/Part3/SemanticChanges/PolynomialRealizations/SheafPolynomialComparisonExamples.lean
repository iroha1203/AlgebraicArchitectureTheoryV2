import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialComparisonStateSquare
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialQuadraticExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelCategory
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedComparisonDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
import Formal.SHIGURE.Part1.NameOnlyInterpretations

/-! # Positive and negative actual polynomial comparison squares

The existing lawful quadratic model over Spec ℤ supplies every endpoint.
The whole native identity endpoint isomorphisms compare its actual collapse
with itself. The same isomorphisms cannot compare that collapse with the
identity change: their state square would kill the existing nonzero unit point.

## Implementation notes

The final fixtures use the original D(2), D(3) parameter marks as entire
endpoint isomorphisms of an independent one-sort empty-primitive theory.
Ordinary inverse squares are proved for variable models before specialization.
Whole-predicate transport then connects the actual compatible marks and the
actual wrong-sign mark on D(3) to fixed-reduct compatibility. The named canonical
transition readout retains the originally given QC proofs without unfolding them.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.SheafPolynomialComparisonExamples
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
open SHIGURE.SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- The actual identity change preserves all original primitives of the quadratic model. -/
def quadraticIdentityChange : SheafPolynomialChange
    (Interpretation.identity theory) quadraticModel quadraticModel :=
  (SheafPolynomialHom.id quadraticModel).toIdentityChange

/-- Every original carrier component of the identity change is the whole sheaf identity. -/
theorem quadraticIdentityChange_onSort (s : signature.SortType) :
    quadraticIdentityChange.onSort s = 𝟙 (quadraticModel.str.carrier s) := rfl

/-- Independent identity carrier isomorphisms preserve the original translated graphs. -/
def quadraticIdentityEndpoint : SheafPolynomialEndpointIso
    (Interpretation.identity theory) quadraticModel quadraticModel where
  onSort s := Iso.refl (quadraticModel.str.carrier s)
  preserves := quadraticIdentityChange.preserves

/-- The noninvertible actual collapse satisfies the raw comparison square with
itself and the original identity theory and endpoint isomorphisms. -/
theorem collapse_rawComparisonSquare :
    SheafPolynomialRawComparisonSquare
      (a := Interpretation.identity theory) (b := Interpretation.identity theory) (Iso.refl theory) (Iso.refl theory) rfl rfl
      collapseChange collapseChange rfl
      (quadraticIdentityEndpoint, quadraticIdentityEndpoint) := by
  intro s
  change collapseChange.onSort s ≫ 𝟙 _ = (𝟙 _ ≫ collapseChange.onSort s) ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

/-- The same literal raw square fails for collapse versus identity, although
both changes separately preserve the original quadratic model. The actual
unit point over Spec ℤ witnesses the failed state component. -/
theorem collapse_identity_not_rawComparisonSquare :
    ¬ SheafPolynomialRawComparisonSquare
      (a := Interpretation.identity theory) (b := Interpretation.identity theory) (Iso.refl theory) (Iso.refl theory) rfl rfl
      collapseChange quadraticIdentityChange rfl
      (quadraticIdentityEndpoint, quadraticIdentityEndpoint) := by
  intro square
  have state := square SortName.state
  change (0 : line ⟶ line) ≫ 𝟙 line = (𝟙 line ≫ 𝟙 line) ≫ 𝟙 line at state
  have zero_identity : (0 : line ⟶ line) = 𝟙 line := by
    simpa only [Category.comp_id, Category.id_comp] using state
  have point := congrArg (fun f : line ⟶ line =>
    SheafPolynomialBasicExamples.unitPoint ≫ (Scheme.Modules.pullback (𝟙 base)).map f)
      zero_identity
  simp only [CategoryTheory.Functor.map_zero, comp_zero] at point
  have mapIdentity := (Scheme.Modules.pullback (𝟙 base)).map_id line
  change (0 : ModulePoint line (𝟙 base)) = SheafPolynomialBasicExamples.unitPoint ≫
    (Scheme.Modules.pullback (𝟙 base)).map (𝟙 line) at point
  rw [mapIdentity] at point
  have compIdentity := Category.comp_id SheafPolynomialBasicExamples.unitPoint
  exact SheafPolynomialBasicExamples.unitPoint_ne_zero (point.trans compIdentity).symm

/-- The positive raw square retains the actual q and both κ cells on every test. -/
theorem collapse_nativeComparisonSquare (Y : Scheme) (g : Y ⟶ base) :
    (polynomialComparisonTestData
      (a := Interpretation.identity theory) (b := Interpretation.identity theory) (Iso.refl theory) (Iso.refl theory) rfl rfl
      (quadraticIdentityEndpoint, quadraticIdentityEndpoint) Y g).StateSquare
        (collapseChange.toPrimitiveChange Y g).comparison.toTotalHom
        (collapseChange.toPrimitiveChange Y g).comparison.toTotalHom rfl :=
  polynomialComparison_stateSquare_of_raw (Iso.refl theory) (Iso.refl theory) rfl rfl
    collapseChange collapseChange rfl (quadraticIdentityEndpoint, quadraticIdentityEndpoint)
    collapse_rawComparisonSquare Y g

namespace TwoThreeFixedReduct

open SheafPolynomialTwoThreeDescentExamples

/-- One independently fixed parameter sort, with no primitive operations. -/
def parameterSignature : Signature.{0} where
  SortType := Unit
  Total := Empty
  totalArity f := nomatch f
  Rel := Empty
  relInputs r := nomatch r
  Partial := Empty
  partialArity p := nomatch p
  Quantity := Empty
  quantityArity q := nomatch q

/-- The parameter source imposes no Laws beyond its empty primitive vocabulary. -/
def parameterTheory : Theory.{0} := parameterSignature.emptyTheory

/-- The independent fixed parameter theory has no relations. -/
instance parameterTheory_rel_empty : IsEmpty parameterTheory.signature.Rel :=
  ⟨fun r => nomatch r⟩

/-- The independent fixed parameter theory has no partial operations. -/
instance parameterTheory_partial_empty : IsEmpty parameterTheory.signature.Partial :=
  ⟨fun p => nomatch p⟩

/-- Empty primitive families have the original unique numerical degree bounds. -/
def parameterBounds : SheafPolynomialDegreeBounds parameterSignature where
  total f := nomatch f
  quantity q := nomatch q

/-- The actual fixed carrier is the original global parameter line over Spec ℤ. -/
def parameterStructure : SheafPolynomialStructure base parameterSignature where
  carrier _ := line
  total f := nomatch f
  quantity q := nomatch q

/-- The independent fixed model has rank one on the original line; all
degree and Law conditions are generated from its empty original vocabulary. -/
def parameterModel : SheafPolynomialModel base parameterTheory (fun _ => 1) parameterBounds where
  str := parameterStructure
  carrierRank _ := quadraticModel.carrierRank SortName.parameter
  bounded := by
    constructor
    · intro f
      nomatch f
    · intro q
      nomatch q
  holds _ _ l := nomatch l

/-- Every source sort of the independent fixed model has the original
whole parameter line as its actual module carrier. -/
@[simp] theorem parameterModel_carrier (s : parameterSignature.SortType) :
    parameterModel.str.carrier s = line := rfl

/-- Actual typed names select only the original parameter sort. -/
def parameterNames : SignatureNames parameterSignature signature where
  onSort _ := SortName.parameter
  onTotal f := nomatch f
  onRel r := nomatch r
  onPartial p := nomatch p
  onQuantity q := nomatch q
  totalArity f := nomatch f
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The existing name interpretation supplies all actual interpretation
obligations, rather than assuming a semantic reduct comparison. -/
def parameterInterpretation : Interpretation parameterTheory (equationTheory actualEquations) :=
  parameterNames.toInterpretation

/-- The selected original source sort is the literal parameter sort. -/
@[simp] theorem parameterInterpretation_onSort (s : parameterSignature.SortType) :
    parameterInterpretation.onSort s = SortName.parameter := by
  cases s
  rfl

/-- Every original parameter mark gives a whole local endpoint iso in the
opposite direction, preserving all original empty primitive graphs. -/
def parameterEndpoint
    (mark : ∀ r : Fin 2, (localData.obj r).str.carrier SortName.parameter ≅
      (Scheme.Modules.pullback (localMap r)).obj line) (r : Fin 2) :
    SheafPolynomialEndpointIso parameterInterpretation (parameterModel.pullback (localCover.f r))
      (localData.obj r) where
  onSort s := by
    cases s
    exact (mark r).symm
  preserves _ _ := {
    total := fun f => nomatch f
    relation := fun r => nomatch r
    partialDomain := fun p => nomatch p
    partialValue := fun p => nomatch p
    quantity := fun q => nomatch q }

/-- All original local isomorphisms, including their inverses, survive the whole endpoint constructor. -/
@[simp] theorem parameterEndpoint_onSort
    (mark : ∀ r : Fin 2, (localData.obj r).str.carrier SortName.parameter ≅
      (Scheme.Modules.pullback (localMap r)).obj line) (r : Fin 2) (s : parameterSignature.SortType) :
    (parameterEndpoint mark r).onSort s =
      (show (parameterModel.pullback (localCover.f r)).str.carrier s ≅
          (localData.obj r).str.carrier (parameterInterpretation.onSort s) from by
        cases s
        exact (mark r).symm) := by
  cases s
  rfl

/-- The original compatible D(2), D(3) parameter marks as whole local endpoint isomorphisms. -/
def goodParameterEndpoint := parameterEndpoint parameterMark

/-- The original wrong-sign parameter mark on D(3), still a legitimate whole local endpoint iso. -/
def badParameterEndpoint := parameterEndpoint badParameterMark

/-- An ordinary square of actual isomorphism marks gives the inverse
ordinary square, with all four category objects kept independent. -/
private theorem inverse_mark_square {𝒜 : Type*} [Category 𝒜] {A B U V : 𝒜}
    (e : A ≅ B) (f : U ≅ V) (a : A ⟶ U) (b : B ⟶ V)
    (h : e.hom ≫ b = a ≫ f.hom) : e.inv ≫ a = b ≫ f.inv := by
  apply (cancel_epi e.hom).1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun k => k ≫ f.inv) h.symm

/-- The parameter model and the original line give the same actual
canonical transition. Both QC proofs are removed by the existing composition
readout before comparing the arrows, without unfolding either proof. -/
private theorem parameterTransition_eq {Y : Scheme} (q : Y ⟶ base) {r l : Fin 2}
    (p : Y ⟶ localCover.X r) (v : Y ⟶ localCover.X l)
    (hp : p ≫ localCover.f r = q) (hv : v ≫ localCover.f l = q) :
    RealizationFamilies.canonicalModuleTransition localCover (parameterModel.str.carrier ())
        (parameterModel.carrierRank ()).1.quasiCoherent q p v hp hv =
      RealizationFamilies.canonicalModuleTransition localCover line
        line_finiteLocallyFree.quasiCoherent q p v hp hv := by
  refine (RealizationFamilies.canonicalModuleTransition_eq_composition localCover
    (parameterModel.str.carrier ()) (parameterModel.carrierRank ()).1.quasiCoherent q p v hp hv).trans ?_
  simpa only [parameterModel_carrier] using
    (RealizationFamilies.canonicalModuleTransition_eq_composition localCover line
      line_finiteLocallyFree.quasiCoherent q p v hp hv).symm

universe u v

/-- Changing the QC proof in an ordinary fixed-mark condition uses an
already generated equality of canonical transitions. The whole module-datum
condition is transported before any concrete model or chart is substituted. -/
private theorem fixedMark_transport_transition
    {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
    (s : sig.SortType) (M : X.Modules) (h₁ h₂ : IsQuasiCoherentModule M)
    (mark : ∀ r, (D.obj r).str.carrier s ≅ (Scheme.Modules.pullback (cover.f r)).obj M)
    (transition : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
      (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
      (hp : p ≫ cover.f r = q) (hv : v ≫ cover.f l = q),
      RealizationFamilies.canonicalModuleTransition cover M h₁ q p v hp hv =
        RealizationFamilies.canonicalModuleTransition cover M h₂ q p v hp hv)
    (compatible : PolynomialFixedMarkCompatible E rank d cover D s M h₁ mark) :
    PolynomialFixedMarkCompatible E rank d cover D s M h₂ mark := by
  intro Y q r l p v hp hv
  exact (congrArg (fun t => (Scheme.Modules.pullback p).map (mark r).hom ≫ t)
    (transition q p v hp hv).symm).trans (compatible q p v hp hv)

/-- An arbitrary whole endpoint family satisfies the original fixed-reduct
condition exactly when its inverse carrier marks satisfy the original ordinary
module-datum condition. All inverse squares are proved at variable models,
so concrete theory, cover and carrier aliases are not unfolded in the fixtures. -/
private theorem fixedReduct_iff_inverseMarks
    {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
    {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {fixedRank : U.signature.SortType → ℕ} {fixedBounds : SheafPolynomialDegreeBounds U.signature}
    (F : SheafPolynomialModel X U fixedRank fixedBounds)
    (a : Interpretation U (equationTheory E))
    (C : ∀ r, SheafPolynomialEndpointIso a (F.pullback (cover.f r)) (D.obj r)) :
    PolynomialFixedReductCompatible E rank d cover D F a C ↔
      ∀ s, PolynomialFixedMarkCompatible E rank d cover D (a.onSort s) (F.str.carrier s)
        (F.carrierRank s).1.quasiCoherent (fun r => ((C r).onSort s).symm) := by
  constructor
  · intro compatible s Y q r l p v hp hv
    have ordinary := (polynomialFixedReductCompatible_iff_original E rank d cover D F a C).mp compatible
    have h := ordinary s (Y := Y) q (r := r) (l := l) p v hp hv
    rw [polynomialCarrierDescentData_hom]
    exact inverse_mark_square ((Scheme.Modules.pullback p).mapIso ((C r).onSort s))
      ((Scheme.Modules.pullback v).mapIso ((C l).onSort s)) _ _ h
  · intro compatible
    apply (polynomialFixedReductCompatible_iff_original E rank d cover D F a C).mpr
    intro s Y q r l p v hp hv
    have h := compatible s (Y := Y) q (r := r) (l := l) p v hp hv
    rw [polynomialCarrierDescentData_hom] at h
    exact inverse_mark_square ((Scheme.Modules.pullback p).mapIso ((C r).onSort s).symm)
      ((Scheme.Modules.pullback v).mapIso ((C l).onSort s).symm) _ _ h

/-- The genuine original local fixed parameter data satisfy the entire
new fixed-reduct predicate, on every ordinary overlap and original source sort. -/
theorem goodParameterEndpoint_compatible :
    PolynomialFixedReductCompatible actualEquations (fun _ => 1) quadraticBounds localCover localData
      parameterModel parameterInterpretation goodParameterEndpoint := by
  apply (fixedReduct_iff_inverseMarks actualEquations (fun _ => 1) quadraticBounds localCover localData
    parameterModel parameterInterpretation goodParameterEndpoint).mpr
  intro s
  cases s
  have compatible : PolynomialFixedMarkCompatible actualEquations (fun _ => 1) quadraticBounds
      localCover localData SortName.parameter line (parameterModel.carrierRank ()).1.quasiCoherent
      parameterMark :=
    fixedMark_transport_transition actualEquations (fun _ => 1) quadraticBounds localCover localData
      SortName.parameter line line_finiteLocallyFree.quasiCoherent
      (parameterModel.carrierRank ()).1.quasiCoherent parameterMark
      (fun {Y} q {r l} p v hp hv => (parameterTransition_eq q p v hp hv).symm)
      (@parameterMark_compatible)
  have native : PolynomialFixedMarkCompatible actualEquations (fun _ => 1) quadraticBounds localCover
      localData (parameterInterpretation.onSort ()) (parameterModel.str.carrier ())
      (parameterModel.carrierRank ()).1.quasiCoherent (fun r => ((goodParameterEndpoint r).onSort ()).symm) := by
    dsimp only [goodParameterEndpoint]
    simp only [parameterEndpoint_onSort, Iso.symm_symm_eq]
    rw [parameterInterpretation_onSort ()]
    simp only [parameterModel_carrier]
    exact @compatible
  exact @native

/-- The actual wrong-sign parameter data fail the whole fixed-reduct
predicate: its inverse ordinary square would contradict the established
D(6) nonzero-line obstruction for the original parameter marks. -/
theorem badParameterEndpoint_not_compatible :
    ¬ PolynomialFixedReductCompatible actualEquations (fun _ => 1) quadraticBounds localCover localData
      parameterModel parameterInterpretation badParameterEndpoint := by
  intro incompatible
  apply badParameterMark_not_compatible
  have native : PolynomialFixedMarkCompatible actualEquations (fun _ => 1) quadraticBounds localCover
      localData (parameterInterpretation.onSort ()) (parameterModel.str.carrier ())
      (parameterModel.carrierRank ()).1.quasiCoherent (fun r => ((badParameterEndpoint r).onSort ()).symm) :=
    ((fixedReduct_iff_inverseMarks actualEquations (fun _ => 1) quadraticBounds localCover localData
      parameterModel parameterInterpretation badParameterEndpoint).mp incompatible) ()
  have compatible : PolynomialFixedMarkCompatible actualEquations (fun _ => 1) quadraticBounds
      localCover localData SortName.parameter line (parameterModel.carrierRank ()).1.quasiCoherent
      badParameterMark := by
    simpa only [badParameterEndpoint, parameterEndpoint_onSort, Iso.symm_symm_eq,
      parameterInterpretation_onSort, parameterModel_carrier] using @native
  have result : PolynomialFixedMarkCompatible actualEquations (fun _ => 1) quadraticBounds
      localCover localData SortName.parameter line line_finiteLocallyFree.quasiCoherent badParameterMark :=
    fixedMark_transport_transition actualEquations (fun _ => 1) quadraticBounds localCover localData
      SortName.parameter line (parameterModel.carrierRank ()).1.quasiCoherent
      line_finiteLocallyFree.quasiCoherent badParameterMark
      (fun {Y} q {r l} p v hp hv => parameterTransition_eq q p v hp hv) (@compatible)
  exact @result

end TwoThreeFixedReduct

end SHIGURE.PolynomialRealizations.SheafPolynomialComparisonExamples
