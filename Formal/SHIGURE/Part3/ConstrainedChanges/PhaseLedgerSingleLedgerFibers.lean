import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerSingleLedgerModels
import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerPartIFibers

/-! # Fixed and evaluated fibers over the single ledger

The phase protocol forgets the extra parameter vertex. The original
admitted record is unchanged, so all three named coefficients still
constrain the comparison. The fixed target is terminal in its protocol
category, which recovers the full fixed and evaluated fibers.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

variable (R : Type u) [CommRing R]

/-- Take the phase-only target of an admitted change to form the single-ledger fiber in Example
8.15. -/
private abbrev singleTarget :=
  finishSingleLedgerChangeFunctor R ⋙ target (SingleLedgerPartIModels R)

/-- Keep the parameter vertex in the target to compare the extended and single-ledger fibers of
Example 8.15. -/
private abbrev extendedTarget :=
  finishPartIChangeFunctor R ⋙ target (PhaseLedgerPartIModels R)

/-- The genuine Construction 8.8 endpoint fiber over the single ledger. -/
abbrev FinishSingleLedgerEndpoint := RecordEndpointFiber
  (finishSingleLedgerChangeFunctor R) .target ⟨singleLedgerPartIModel R⟩

/-- Apply the target functor to the change comparison at an admitted record to transport its marking
in Example 8.15. -/
private def targetOfForgottenChange (x : FinishAdmitted R) :
    (partIForgetParameters R).core.obj ((extendedTarget R).obj x) ≅ (singleTarget R).obj x :=
  (target (SingleLedgerPartIModels R)).mapIso ((finishSingleLedgerChange_comparison R).app x)

/-- Lift the fixed-target isomorphism after forgetting the parameter vertex to the core for endpoint
transport in Example 8.15. -/
private def coreForgottenTarget :
    (partIForgetParameters R).core.obj ⟨fixedLedgerPartIModel R⟩ ≅
      (⟨singleLedgerPartIModel R⟩ : ModelGroupoid (SingleLedgerPartIModels R)) :=
  Core.isoMk (partIForgetParameters_target R)

/-- An extended fiber identification gives the identification of the actual phase-only target. -/
def forgetPartIEndpointIdentification (x : FinishPartIEndpoint R) :
    (singleTarget R).obj x.fst ≅ ⟨singleLedgerPartIModel R⟩ :=
  (targetOfForgottenChange R x.fst).symm ≪≫
    (partIForgetParameters R).core.mapIso x.iso ≪≫ coreForgottenTarget R

/-- The record and its entire comparison are retained on forgetting the model extension. -/
def forgetPartIEndpointParameters : FinishPartIEndpoint R ⥤ FinishSingleLedgerEndpoint R where
  obj x := endpointFiberObj (singleTarget R) ⟨singleLedgerPartIModel R⟩ x.fst
    (forgetPartIEndpointIdentification R x)
  map f := endpointFiberHom (singleTarget R) ⟨singleLedgerPartIModel R⟩ f.fst
    (singleLedgerPartI_core_hom_eq R _ _)
  map_id _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- The comparison sends the chosen endpoint iso through the actual change restriction. -/
theorem forgetPartIEndpointParameters_iso (x : FinishPartIEndpoint R) :
    ((forgetPartIEndpointParameters R).obj x).iso = forgetPartIEndpointIdentification R x :=
  rfl

/-- All fixed identifications over the single ledger are recovered, with their underlying records. -/
theorem forgetPartIEndpointParameters_surjective :
    Function.Surjective (forgetPartIEndpointParameters R).obj := by
  rintro ⟨x, ⟨vertex⟩, iso⟩
  cases vertex
  let y := (finishPartIEndpointMap R).obj (finishEndpointObj R x)
  refine ⟨y, ?_⟩
  exact congrArg (endpointFiberObj (singleTarget R) ⟨singleLedgerPartIModel R⟩ x)
    (Iso.ext (singleLedgerPartI_core_hom_eq R _ _))

/-- Lift comparisons through the Part I equivalence to the two terminal readouts to show uniqueness
at the extended target of Example 8.15. -/
private theorem extendedLedger_core_hom_eq
    (f g : (⟨fixedLedgerPartIModel R⟩ : ModelGroupoid (PhaseLedgerPartIModels R)) ⟶
      ⟨fixedLedgerPartIModel R⟩) : f = g := by
  let E := (phaseLedgerPartIEquiv R).core.functor
  let D : ModelGroupoid (NamedPhaseModels R) := ⟨fixedLedgerModel R⟩
  obtain ⟨f₀, hf⟩ := E.map_surjective (X := D) (Y := D) f
  obtain ⟨g₀, hg⟩ := E.map_surjective (X := D) (Y := D) g
  have h : f₀ = g₀ :=
    Core.hom_ext (Prod.hom_ext (Over.mkIdTerminal.hom_ext f₀.iso.hom.1 g₀.iso.hom.1)
      (Over.mkIdTerminal.hom_ext f₀.iso.hom.2 g₀.iso.hom.2))
  rw [← hf, ← hg, h]

/-- Project the endpoint fiber of Construction 8.8 to its original records to detect comparisons
after a change of target. -/
private abbrev endpointRecords {C M : Type*} [Category* C] [Category* M]
    (F : C ⥤ M) (a : M) : EndpointFiber F a ⥤ C :=
  CategoricalPullback.π₁ _ _

/-- A functor over records and onto objects is an equivalence in Construction 8.8 if maps into the
first fixed target are unique. -/
private theorem endpointEquivalenceOfRecords
    {C M N : Type*} [Category* C] [Category* M] [Category* N]
    {F : C ⥤ M} {G : C ⥤ N} {a : M} {b : N}
    (K : EndpointFiber F a ⥤ EndpointFiber G b)
    (projection : K ⋙ endpointRecords G b = endpointRecords F a)
    (unique : ∀ x : C, Subsingleton (F.obj x ⟶ a))
    (onto : Function.Surjective K.obj) : K.IsEquivalence := by
  letI : (endpointRecords F a).Faithful := ⟨fun {_ _ f g} h =>
    CategoricalPullback.hom_ext h (Subsingleton.elim _ _)⟩
  letI : (endpointRecords G b).Faithful := ⟨fun {_ _ f g} h =>
    CategoricalPullback.hom_ext h (Subsingleton.elim _ _)⟩
  letI : (endpointRecords F a).Full := ⟨fun {x _} f =>
    ⟨endpointFiberHom F a f ((unique x.fst).elim _ _), rfl⟩⟩
  letI : (K ⋙ endpointRecords G b).Full := by
    rw [projection]
    infer_instance
  exact ⟨CategoryTheory.Functor.Faithful.of_comp_eq projection,
    CategoryTheory.Functor.Full.of_comp_faithful K (endpointRecords G b),
    CategoryTheory.Functor.essSurj_of_surj (F := K) onto⟩

/-- Forgetting the parameter vertex leaves the named record unchanged, giving the projection
identity for the endpoint equivalence of Example 8.15. -/
private theorem forgetPartIEndpointParameters_records :
    forgetPartIEndpointParameters R ⋙ endpointRecords (singleTarget R) ⟨singleLedgerPartIModel R⟩ =
      endpointRecords (extendedTarget R) ⟨fixedLedgerPartIModel R⟩ :=
  rfl

/-- All comparison maps in the phase-only fiber are precisely the original comparisons. -/
theorem forgetPartIEndpointParameters_isEquivalence :
    (forgetPartIEndpointParameters R).IsEquivalence := by
  refine endpointEquivalenceOfRecords (forgetPartIEndpointParameters R)
    (forgetPartIEndpointParameters_records R) ?_ (forgetPartIEndpointParameters_surjective R)
  intro x
  exact ⟨extendedLedger_core_hom_eq R⟩

/-- Fixed coordinates make the candidate constant along endpoint comparisons, so evaluation in
Example 8.15 can use a discrete candidate groupoid. -/
private def singleLedgerEndpointCandidates : FinishSingleLedgerEndpoint R ⥤ CandidateGroupoid R where
  obj x := Discrete.mk (x.fst.toCandidate R)
  map f := Discrete.eqToHom (congrArg (FinishAdmitted.toCandidate R)
    (finishAdmitted_eq_of_hom R f.fst))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The evaluation still reads the named coordinates of the admitted record. -/
def finishSingleLedgerEvaluation : FinishSingleLedgerEndpoint R ⥤ Discrete (R × R) :=
  singleLedgerEndpointCandidates R ⋙
    Discrete.functor (fun p : Candidate R => Discrete.mk (p.val.delta, p.val.mu))

/-- Evaluation commutes with forgetting the model extension on objects and comparisons. -/
theorem forgetPartIEndpointParameters_evaluation :
    forgetPartIEndpointParameters R ⋙ finishSingleLedgerEvaluation R =
      finishPartICoefficientEvaluation R := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (h_map := ?_)
  intros
  exact Subsingleton.elim _ _

/-- The genuine conditional fiber over the single ledger carries both specified identifications. -/
abbrev FinishSingleLedgerUnitFiber := ConditionalFiber
  (singleTarget R) ⟨singleLedgerPartIModel R⟩ (finishSingleLedgerEvaluation R) (finishUnitValues R)

/-- Given pointwise equality of discrete evaluations, lift the endpoint functor through the chosen
subset in Construction 8.8. -/
private def evaluatedFiberMap
    {C D E : Type*} [Groupoid C] [Groupoid D]
    (U : C ⥤ D) (F : C ⥤ Discrete E) (G : D ⥤ Discrete E) (V : Set E)
    (valueEq : ∀ x, F.obj x = G.obj (U.obj x)) : EvaluatedFiber F V ⥤ EvaluatedFiber G V where
  obj x := ⟨U.obj x.fst, x.snd, (eqToIso (valueEq x.fst)).symm ≪≫ x.iso⟩
  map f := ⟨U.map f.fst, f.snd, Subsingleton.elim _ _⟩
  map_id x := CategoricalPullback.hom_ext
    (CategoryTheory.Functor.map_id U x.fst) (Subsingleton.elim _ _)
  map_comp f g := CategoricalPullback.hom_ext
    (CategoryTheory.Functor.map_comp U f.fst g.fst) (Subsingleton.elim _ _)

/-- Lift surjectivity on endpoints through matching evaluations by reusing the selected value in
Construction 8.8. -/
private theorem evaluatedFiberMap_surjective
    {C D E : Type*} [Groupoid C] [Groupoid D]
    (U : C ⥤ D) (F : C ⥤ Discrete E) (G : D ⥤ Discrete E) (V : Set E)
    (valueEq : ∀ x, F.obj x = G.obj (U.obj x))
    (onto : Function.Surjective U.obj) :
    Function.Surjective (evaluatedFiberMap U F G V valueEq).obj := by
  rintro ⟨target, value, iso⟩
  obtain ⟨source, rfl⟩ := onto target
  refine ⟨⟨source, value, eqToIso (valueEq source) ≪≫ iso⟩, ?_⟩
  exact congrArg (fun w => (⟨U.obj source, value, w⟩ : EvaluatedFiber G V))
    (Iso.ext (Subsingleton.elim _ _))

/-- The endpoint evaluation square preserves the pair (δ, μ) needed to lift parameter forgetting to
the unit locus in Example 8.15. -/
private theorem forgetPartIUnitParameters_value_eq (x : FinishPartIEndpoint R) :
    (finishPartICoefficientEvaluation R).obj x =
      (finishSingleLedgerEvaluation R).obj ((forgetPartIEndpointParameters R).obj x) :=
  congrArg (fun F : FinishPartIEndpoint R ⥤ Discrete (R × R) => F.obj x)
    (forgetPartIEndpointParameters_evaluation R).symm

/-- Forget the extra model vertex in the unit fiber while preserving the value identification. -/
def forgetPartIUnitParameters : FinishPartIUnitFiber R ⥤ FinishSingleLedgerUnitFiber R :=
  evaluatedFiberMap (forgetPartIEndpointParameters R) (finishPartICoefficientEvaluation R)
    (finishSingleLedgerEvaluation R) (finishUnitValues R) (forgetPartIUnitParameters_value_eq R)

/-- The retained value iso is the chosen iso of the extended solution. -/
theorem forgetPartIUnitParameters_value_iso (x : FinishPartIUnitFiber R) :
    (show (finishPartICoefficientEvaluation R).obj x.fst ≅
        (Discrete.functor (fun e : finishUnitValues R => Discrete.mk e.val)).obj x.snd
      from ((forgetPartIUnitParameters R).obj x).iso) = x.iso :=
  Iso.ext (Subsingleton.elim _ _)

/-- Project the evaluated fiber to its endpoints to detect comparisons using the discrete values of
Construction 8.8. -/
private abbrev evaluatedRecordProjection {C E : Type*} [Groupoid C]
    (F : C ⥤ Discrete E) (V : Set E) : EvaluatedFiber F V ⥤ C :=
  CategoricalPullback.π₁ _ _

/-- A map onto evaluated objects lying over an endpoint equivalence recovers all comparisons because
the selector in Construction 8.8 is a subset. -/
private theorem evaluatedEquivalenceOfEndpoints
    {C D E : Type*} [Groupoid C] [Groupoid D]
    {F : C ⥤ Discrete E} {G : D ⥤ Discrete E} {V : Set E}
    (U : C ⥤ D) [U.IsEquivalence]
    (K : EvaluatedFiber F V ⥤ EvaluatedFiber G V)
    (projection : K ⋙ evaluatedRecordProjection G V = evaluatedRecordProjection F V ⋙ U)
    (onto : Function.Surjective K.obj) : K.IsEquivalence := by
  letI : (evaluatedRecordProjection F V).Faithful := ⟨fun {_ _ _ _} h =>
    CategoricalPullback.hom_ext h (Subsingleton.elim _ _)⟩
  letI : (evaluatedRecordProjection G V).Faithful := ⟨fun {_ _ _ _} h =>
    CategoricalPullback.hom_ext h (Subsingleton.elim _ _)⟩
  letI : (evaluatedRecordProjection F V).Full := ⟨fun {x y} f => by
    have hxy : x.snd.as = y.snd.as := Subtype.ext
      ((Discrete.eq_of_hom x.iso.hom).symm.trans
        ((Discrete.eq_of_hom (F.map f)).trans (Discrete.eq_of_hom y.iso.hom)))
    exact ⟨⟨f, Discrete.eqToHom hxy, Subsingleton.elim _ _⟩, rfl⟩⟩
  letI : (K ⋙ evaluatedRecordProjection G V).Full := by
    rw [projection]
    infer_instance
  exact ⟨CategoryTheory.Functor.Faithful.of_comp_eq projection,
    CategoryTheory.Functor.Full.of_comp_faithful K (evaluatedRecordProjection G V),
    CategoryTheory.Functor.essSurj_of_surj (F := K) onto⟩

/-- When evaluations agree pointwise, projecting the lifted map recovers the given endpoint functor
in Construction 8.8. -/
private theorem evaluatedFiberMap_projection
    {C D E : Type*} [Groupoid C] [Groupoid D]
    (U : C ⥤ D) (F : C ⥤ Discrete E) (G : D ⥤ Discrete E) (V : Set E)
    (valueEq : ∀ x, F.obj x = G.obj (U.obj x)) :
    evaluatedFiberMap U F G V valueEq ⋙ evaluatedRecordProjection G V =
      evaluatedRecordProjection F V ⋙ U :=
  rfl

/-- Use preservation of the coefficient pair to identify the projection of the unit fiber map with
endpoint forgetting in Example 8.15. -/
private theorem forgetPartIUnitParameters_projection :
    forgetPartIUnitParameters R ⋙ evaluatedRecordProjection (finishSingleLedgerEvaluation R) (finishUnitValues R) =
      evaluatedRecordProjection (finishPartICoefficientEvaluation R) (finishUnitValues R) ⋙
        forgetPartIEndpointParameters R :=
  evaluatedFiberMap_projection (forgetPartIEndpointParameters R) (finishPartICoefficientEvaluation R)
    (finishSingleLedgerEvaluation R) (finishUnitValues R) (forgetPartIUnitParameters_value_eq R)

/-- Lift surjectivity of parameter forgetting to the solutions of Example 8.15 by preserving the two
invertible coordinates. -/
private theorem forgetPartIUnitParameters_surjective :
    Function.Surjective (forgetPartIUnitParameters R).obj :=
  evaluatedFiberMap_surjective (forgetPartIEndpointParameters R) (finishPartICoefficientEvaluation R)
    (finishSingleLedgerEvaluation R) (finishUnitValues R) (forgetPartIUnitParameters_value_eq R)
    (forgetPartIEndpointParameters_surjective R)

/-- Every unit solution and every comparison over the actual single ledger are recovered. -/
theorem forgetPartIUnitParameters_isEquivalence :
    (forgetPartIUnitParameters R).IsEquivalence := by
  letI := forgetPartIEndpointParameters_isEquivalence R
  exact evaluatedEquivalenceOfEndpoints (forgetPartIEndpointParameters R) (forgetPartIUnitParameters R)
    (forgetPartIUnitParameters_projection R) (forgetPartIUnitParameters_surjective R)

end SHIGURE.ConstrainedChanges.PhaseLedger
