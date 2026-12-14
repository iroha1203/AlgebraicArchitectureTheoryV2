import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerPartIModels

/-! # The fixed and conditional finish fibers in the Part I model category -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

variable (R : Type u) [CommRing R]

/-- The marked genuine fixed model is the endpoint of the original change. -/
abbrev FinishPartIEndpoint := RecordEndpointFiber
  (finishPartIChangeFunctor R) .target ⟨fixedLedgerPartIModel R⟩

/-- Project admitted changes of Example 8.15 to their named ledger targets before comparing endpoint
identifications. -/
private abbrev oldTarget :=
  finishChangeFunctor R ⋙ target (NamedPhaseModels R)

/-- Take targets of the interpreted changes to form the Part I fixed-ledger fiber of Example 8.15.
-/
private abbrev newTarget :=
  finishPartIChangeFunctor R ⋙ target (PhaseLedgerPartIModels R)

/-- Use the model equivalence on cores to carry the fixed-target equation of Construction 8.8 to the
Part I ledger. -/
private abbrev ledgerCore := (phaseLedgerPartIEquiv R).core.functor

/-- Transport the actual fixed-target identification as well as the admitted record. -/
def finishPartIEndpointMap : FinishEndpoint R ⥤ FinishPartIEndpoint R where
  obj x := endpointFiberObj (newTarget R) ⟨fixedLedgerPartIModel R⟩ x.fst
    ((ledgerCore R).mapIso x.iso)
  map {x y} f := endpointFiberHom (newTarget R) ⟨fixedLedgerPartIModel R⟩ f.fst (by
    change (ledgerCore R).map ((oldTarget R).map f.fst) ≫ (ledgerCore R).map y.iso.hom =
      (ledgerCore R).map x.iso.hom
    rw [← CategoryTheory.Functor.map_comp, endpointFiber_hom_condition (oldTarget R) ⟨fixedLedgerModel R⟩ f])
  map_id _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- The image identification is the image of the original one, including its map. -/
theorem finishPartIEndpointMap_iso (x : FinishEndpoint R) :
    ((finishPartIEndpointMap R).obj x).iso = (ledgerCore R).mapIso x.iso := rfl

/-- Every marked target identification in the genuine category is recovered. -/
theorem finishPartIEndpointMap_surjective :
    Function.Surjective (finishPartIEndpointMap R).obj := by
  intro y
  rcases y with ⟨a, ⟨vertex⟩, iso⟩
  cases vertex
  let F := ledgerCore R
  let hF := CategoryTheory.Functor.FullyFaithful.ofFullyFaithful F
  let pre : (oldTarget R).obj a ≅ ⟨fixedLedgerModel R⟩ := hF.isoEquiv.symm iso
  have h : F.mapIso pre = iso := hF.isoEquiv.apply_symm_apply iso
  refine ⟨endpointFiberObj (oldTarget R) ⟨fixedLedgerModel R⟩ a pre, ?_⟩
  exact congrArg (endpointFiberObj (newTarget R) ⟨fixedLedgerPartIModel R⟩ a) h

/-- The genuine fixed-target fiber has the same records and all the same comparisons. -/
theorem finishPartIEndpointMap_isEquivalence : (finishPartIEndpointMap R).IsEquivalence := by
  letI : (finishPartIEndpointMap R).Faithful := ⟨fun {_ _ f g} h =>
    CategoricalPullback.hom_ext (congrArg (fun k => k.fst) h) (Subsingleton.elim _ _)⟩
  letI : (finishPartIEndpointMap R).Full := ⟨fun {x y} f => by
    have h := endpointFiber_hom_condition (newTarget R) ⟨fixedLedgerPartIModel R⟩ f
    change (ledgerCore R).map ((oldTarget R).map f.fst) ≫ (ledgerCore R).map y.iso.hom =
      (ledgerCore R).map x.iso.hom at h
    rw [← CategoryTheory.Functor.map_comp] at h
    refine ⟨endpointFiberHom (oldTarget R) ⟨fixedLedgerModel R⟩ f.fst
      ((ledgerCore R).map_injective h), ?_⟩
    exact CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)⟩
  letI : (finishPartIEndpointMap R).EssSurj := CategoryTheory.Functor.essSurj_of_surj (F := finishPartIEndpointMap R)
    (finishPartIEndpointMap_surjective R)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Read the original candidate data from the genuine fixed-target fiber. -/
def partIEndpointCandidates : FinishPartIEndpoint R ⥤ CandidateGroupoid R where
  obj x := Discrete.mk (x.fst.toCandidate R)
  map f := Discrete.eqToHom (congrArg (FinishAdmitted.toCandidate R)
    (finishAdmitted_eq_of_hom R f.fst))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Read the same two coefficients after the genuine fixed-target comparison. -/
def finishPartICoefficientEvaluation : FinishPartIEndpoint R ⥤ Discrete (R × R) :=
  partIEndpointCandidates R ⋙ Discrete.functor (fun p : Candidate R => Discrete.mk (p.val.delta, p.val.mu))

/-- The coefficient readout, including its comparison maps, is unchanged. -/
theorem finishPartICoefficientEvaluation_comp :
    finishPartIEndpointMap R ⋙ finishPartICoefficientEvaluation R = finishCoefficientEvaluation R :=
  rfl

/-- The original unit open is imposed on the genuine fixed-target fiber. -/
abbrev FinishPartIUnitFiber := ConditionalFiber
  (newTarget R) ⟨fixedLedgerPartIModel R⟩
  (finishPartICoefficientEvaluation R) (finishUnitValues R)

/-- Carry both identifications of the actual conditional solution into the Part I fiber. -/
def finishPartIUnitMap : FinishUnitFiber R ⥤ FinishPartIUnitFiber R where
  obj x := ⟨(finishPartIEndpointMap R).obj x.fst, x.snd, x.iso⟩
  map f := ⟨(finishPartIEndpointMap R).map f.fst, f.snd, f.w⟩
  map_id x := by
    apply CategoricalPullback.hom_ext
    · change (finishPartIEndpointMap R).map (𝟙 x.fst) = 𝟙 _
      exact CategoryTheory.Functor.map_id (finishPartIEndpointMap R) x.fst
    · exact Subsingleton.elim _ _
  map_comp f g := by
    apply CategoricalPullback.hom_ext
    · change (finishPartIEndpointMap R).map (f.fst ≫ g.fst) =
        (finishPartIEndpointMap R).map f.fst ≫ (finishPartIEndpointMap R).map g.fst
      exact CategoryTheory.Functor.map_comp (finishPartIEndpointMap R) f.fst g.fst
    · exact Subsingleton.elim _ _

/-- The value identification is the same map of named coordinate values. -/
theorem finishPartIUnitMap_iso (x : FinishUnitFiber R) :
    (show (finishCoefficientEvaluation R).obj x.fst ≅
        (Discrete.functor (fun e : finishUnitValues R => Discrete.mk e.val)).obj x.snd
      from ((finishPartIUnitMap R).obj x).iso) = x.iso := rfl

/-- The genuine conditional fiber has every original solution and comparison. -/
theorem finishPartIUnitMap_isEquivalence : (finishPartIUnitMap R).IsEquivalence := by
  letI := finishPartIEndpointMap_isEquivalence R
  let F := finishPartIEndpointMap R
  letI : (finishPartIUnitMap R).Faithful := ⟨fun {_ _ f g} h => by
    have first := congrArg (fun k => k.fst) h
    change F.map f.fst = F.map g.fst at first
    exact CategoricalPullback.hom_ext (F.map_injective first) (Subsingleton.elim _ _)⟩
  letI : (finishPartIUnitMap R).Full := ⟨fun {x y} f => by
    let g := F.preimage f.fst
    have hg : F.map g = f.fst := F.map_preimage f.fst
    refine ⟨⟨g, f.snd, ?_⟩, CategoricalPullback.hom_ext hg (Subsingleton.elim _ _)⟩
    have h := f.w
    rw [← hg] at h
    exact h⟩
  letI : (finishPartIUnitMap R).EssSurj := CategoryTheory.Functor.essSurj_of_surj (F := finishPartIUnitMap R) (by
    intro y
    rcases y with ⟨y, value, iso⟩
    obtain ⟨x, rfl⟩ := finishPartIEndpointMap_surjective R y
    exact ⟨⟨x, value, iso⟩, rfl⟩)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end SHIGURE.ConstrainedChanges.PhaseLedger
