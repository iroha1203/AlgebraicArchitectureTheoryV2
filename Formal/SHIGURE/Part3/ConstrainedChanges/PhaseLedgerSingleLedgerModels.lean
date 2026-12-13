import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerPartIModels

/-! # The single-ledger target of Example 8.15

The fixed model is the identity protocol on the atomic ledger action pulled
back along the phase-word translation. Named coefficients remain in the
admitted records. Forgetting the parameter vertex of the extended Part I
presentation gives the same phase comparison.

## Implementation notes

The extended Part I presentation retains the parameter vertex so that the
model comparison also sees the named coefficients and their maps. The
specified target uses the phase vocabulary because the fixed observation
of Example 8.15 is the single ledger. Taking the extended model as the
target would include the parameter vertex in the fixed observation.
`partIForgetParameters` reads the phase factor of the extended protocol,
and `partIForgetParameters_comparison` identifies this with reading that
phase factor directly on objects and arrows.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

variable (R : Type u) [CommRing R]

/-- The Part I model category with the single ledger as observation. -/
abbrev SingleLedgerPartIModels := Protocol.Models (atomicAction R)

/-- Apply Theorem 2.12 with the atomic action fixed to interpret the phase-only ledger and its
comparisons in Example 8.15. -/
private def singleLedgerProtocolEquivalence :
    Protocol (atomicAction R) ≌ SingleLedgerPartIModels R :=
  Cat.equivOfIso (Protocol.modelIso (atomicAction R))

/-- Retain the original phase protocol and interpret it in the genuine Part I model category. -/
def namedPhaseToSingleLedger : NamedPhaseModels R ⥤ SingleLedgerPartIModels R :=
  CategoryTheory.Prod.fst (Over (atomicAction R)) (Over (Parameters R : Type u)) ⋙
    (singleLedgerProtocolEquivalence R).functor

/-- The specified target is the Part I model of the identity single-ledger protocol. -/
def singleLedgerPartIModel : SingleLedgerPartIModels R :=
  (singleLedgerProtocolEquivalence R).functor.obj (Over.mk (𝟙 (atomicAction R)))

/-- The source retains the actual phase carriers, operations, and observation. -/
def singleLedgerSourceModel (p : Candidate R) : SingleLedgerPartIModels R :=
  (namedPhaseToSingleLedger R).obj (namedPhaseModel R p)

/-- The original phase projection is a structural map to the specified single ledger. -/
def singleLedgerPartIChange (p : Candidate R) : singleLedgerSourceModel R p ⟶ singleLedgerPartIModel R :=
  (namedPhaseToSingleLedger R).map (namedPhaseChange R p)

/-- The single ledger has carrier `R` at every phase of its pulled-back vocabulary. -/
theorem singleLedgerPartI_carrier (s : Phase R) :
    (singleLedgerPartIModel R).model.obj.carrier (.inl ((Paths.of (Phase R)).obj s)) = R :=
  rfl

/-- Totality of atomic steps extends to every translated path, ensuring the single-ledger
observation in Example 8.15 is defined. -/
private theorem atomic_path_dom {s t : Ledger.AtomicSort R} (w : Quiver.Path s t) (x : R) :
    ((Ledger.atomic R).run w x).Dom := by
  induction w with
  | nil => exact True.intro
  | cons _ _ ih => exact ⟨ih, True.intro⟩

/-- The complete atomic interpretation is the original `Ledger.atomic` run along translated words. -/
theorem atomicAction_map_translated_run {s t : Phase R} (w : Quiver.Path s t) (x : R) :
    Part.some ((atomicAction R).map
      (show (Paths.of (Phase R)).obj s ⟶ (Paths.of (Phase R)).obj t from w) x) =
      (Ledger.atomic R).run ((translation R).word w) x := by
  induction w with
  | nil => rfl
  | cons w e ih =>
    change Part.some ((Paths.lift (atomicGenerators R)).map (w.cons e) x) = _
    rw [Paths.lift_cons, WordTranslation.word, PartialSystem.run_comp, ← ih, Part.bind_some]
    exact (Part.eq_some_iff.mpr ⟨atomic_path_dom R ((translation R).onEdge e) _, rfl⟩).symm

/-- Every actual target symbol evaluates the corresponding translated atomic word. -/
theorem singleLedgerPartI_path_apply {s t : Phase R} (w : Quiver.Path s t) (x : R) :
    Part.some (Protocol.symbolValue (singleLedgerPartIModel R).model.obj
      (.step (show (Paths.of (Phase R)).obj s ⟶ (Paths.of (Phase R)).obj t from w)) x) =
      (Ledger.atomic R).run ((translation R).word w) x :=
  atomicAction_map_translated_run R w x

/-- Every actual source symbol evaluates the original typed execution on the same states. -/
theorem singleLedgerSource_path_apply (p : Candidate R) {s t : Phase R} (w : Quiver.Path s t)
    (x : (system R p.val).State s) (h : ((system R p.val).run w x).Dom) :
    Protocol.symbolValue (singleLedgerSourceModel R p).model.obj
      (.step (show (Paths.of (Phase R)).obj s ⟶ (Paths.of (Phase R)).obj t from w)) x =
      ((system R p.val).run w x).get h :=
  phaseAction_map_eq_run R p w x h

/-- The structural map of the genuine change reads the total balance in either phase. -/
theorem singleLedgerPartI_change_apply (p : Candidate R) (s : Phase R) (x : (system R p.val).State s) :
    (singleLedgerPartIChange R p).val.hom.hom.onSort (.inl ((Paths.of (Phase R)).obj s)) x =
      (projection R p.val).mapState s x :=
  rfl

/-- The fixed single-ledger identification is unique, as in the terminal over object. -/
theorem singleLedgerPartI_core_hom_eq
    (f g : (⟨singleLedgerPartIModel R⟩ : ModelGroupoid (SingleLedgerPartIModels R)) ⟶
      ⟨singleLedgerPartIModel R⟩) : f = g := by
  let E := singleLedgerProtocolEquivalence R
  let D : Protocol (atomicAction R) := Over.mk (𝟙 (atomicAction R))
  apply Core.hom_ext
  obtain ⟨f₀, hf⟩ := E.functor.map_surjective (X := D) (Y := D) f.iso.hom
  obtain ⟨g₀, hg⟩ := E.functor.map_surjective (X := D) (Y := D) g.iso.hom
  rw [← hf, ← hg, Over.mkIdTerminal.hom_ext f₀ g₀]

/-- Forget the parameter vertex through the actual protocol presentation of an extended model. -/
def partIForgetParameters : PhaseLedgerPartIModels R ⥤ SingleLedgerPartIModels R :=
  (phaseLedgerPartIEquiv R).inverse ⋙ namedPhaseToSingleLedger R

/-- Forgetting the extension commutes with reading the original phase protocol on all arrows. -/
def partIForgetParameters_comparison :
    (phaseLedgerPartIEquiv R).functor ⋙ partIForgetParameters R ≅ namedPhaseToSingleLedger R :=
  (CategoryTheory.Functor.associator (phaseLedgerPartIEquiv R).functor
    (phaseLedgerPartIEquiv R).inverse (namedPhaseToSingleLedger R)).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight (phaseLedgerPartIEquiv R).unitIso.symm
        (namedPhaseToSingleLedger R) ≪≫
      CategoryTheory.Functor.leftUnitor (namedPhaseToSingleLedger R)

/-- The extended fixed model forgets to the specified single ledger. -/
def partIForgetParameters_target :
    (partIForgetParameters R).obj (fixedLedgerPartIModel R) ≅ singleLedgerPartIModel R :=
  (partIForgetParameters_comparison R).app (fixedLedgerModel R)

/-- Admitted output records give actual changes with the specified ledger as target. -/
def finishSingleLedgerChangeFunctor : FinishAdmitted R ⥤ ChangeGroupoid (SingleLedgerPartIModels R) :=
  finishChangeFunctor R ⋙ mapChanges (namedPhaseToSingleLedger R)

/-- The admitted record uses its actual phase projection as a change. -/
theorem finishSingleLedgerChange_obj (x : FinishAdmitted R) :
    (finishSingleLedgerChangeFunctor R).obj x =
      change (SingleLedgerPartIModels R) (singleLedgerPartIChange R (x.toCandidate R)) :=
  rfl

/-- The full change and all its comparisons restrict to the same single-ledger change. -/
def finishSingleLedgerChange_comparison :
    finishPartIChangeFunctor R ⋙ mapChanges (partIForgetParameters R) ≅
      finishSingleLedgerChangeFunctor R :=
  CategoryTheory.Functor.associator (finishChangeFunctor R) (mapChanges (phaseLedgerPartIEquiv R).functor)
      (mapChanges (partIForgetParameters R)) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (finishChangeFunctor R)
      ((mapChangesComp (phaseLedgerPartIEquiv R).functor (partIForgetParameters R)).symm ≪≫
        mapChangesIso (partIForgetParameters_comparison R))

end SHIGURE.ConstrainedChanges.PhaseLedger
