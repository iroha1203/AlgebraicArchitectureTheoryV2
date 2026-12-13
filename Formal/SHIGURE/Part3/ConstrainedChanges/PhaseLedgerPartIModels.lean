import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerFinishFiber
import Formal.SHIGURE.Part1.Protocol
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Sums.Products

/-! # The phase ledger as a fixed-observation model

The execution category contains the original typed phase paths and a
separate parameter vertex. The observation protocol uses the original
translated atomic paths and the parameter space. Theorem 2.12 then
interprets both families and their comparisons in a single Part I model.

## Implementation notes

Using only the original phase paths would omit the independently named
parameter triple from the observation protocol. At `mu = 0`, the finish
formula is independent of `rho` (`mu_zero_finish_independent`), so the
state operations cannot recover that coordinate. A separate parameter
vertex with only its identity operation records the original named point
without adding phase transitions. The joined protocol retains both
readouts, and its Part I comparisons preserve the named triple
(`partI_parameters_eq`).
-/

universe u v w z

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory SHIGURE.SemanticChanges

section ProductSlices

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
variable (X : C) (Y : D)

/-- Pair maps over two fixed objects componentwise to combine the phase and parameter observations
of Example 8.15. -/
private def pairOver : Over X × Over Y ⥤ Over (X, Y) where
  obj A := Over.mk (X := (X, Y)) (Y := (A.1.left, A.2.left)) (A.1.hom, A.2.hom)
  map f := Over.homMk (f.1.left, f.2.left) (Prod.hom_ext (Over.w f.1) (Over.w f.2))
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

/-- Split objects and commuting triangles into their two components to justify recovery of both
observations in Example 8.15. -/
private theorem pairOver_isEquivalence : (pairOver X Y).IsEquivalence := by
  letI : (pairOver X Y).Full := ⟨fun f =>
    ⟨(Over.homMk f.left.1 (congrArg (fun k => k.1) (Over.w f)),
       Over.homMk f.left.2 (congrArg (fun k => k.2) (Over.w f))),
      Over.OverMorphism.ext rfl⟩⟩
  letI : (pairOver X Y).Faithful := ⟨fun {_ _ f g} h => by
    have hleft := congrArg (fun k => k.left) h
    exact Prod.hom_ext (Over.OverMorphism.ext (congrArg (fun k => k.1) hleft))
      (Over.OverMorphism.ext (congrArg (fun k => k.2) hleft))⟩
  letI : (pairOver X Y).EssSurj := ⟨fun A =>
    ⟨(Over.mk A.hom.1, Over.mk A.hom.2),
      ⟨Over.isoMk (prod.etaIso A.left) (by
        apply Prod.hom_ext
        · exact Category.id_comp _
        · exact Category.id_comp _)⟩⟩⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Use the slice equivalence for two given targets to combine the atomic action and the parameter
space in Example 8.15. -/
private def pairOverEquiv : Over X × Over Y ≌ Over (X, Y) := by
  letI := pairOver_isEquivalence X Y
  exact (pairOver X Y).asEquivalence

end ProductSlices

variable (R : Type u) [CommRing R]

/-- The phase paths and the independent parameter sort in one execution category. -/
abbrev LedgerExecution := Paths (Phase R) ⊕ Discrete (PUnit.{u+1})

/-- The parameter sort is an execution vertex with only its identity operation. -/
def ledgerParameterVertex : LedgerExecution R := .inr ⟨PUnit.unit⟩

/-- Use the isolated parameter vertex to join a phase action and a parameter set into one execution
functor for Theorem 2.12 in Example 8.15. -/
private def joinLedgerActions :
    ((Paths (Phase R) ⥤ Type u) × Type u) ≌ (LedgerExecution R ⥤ Type u) :=
  ((CategoryTheory.Equivalence.refl (C := (Paths (Phase R) ⥤ Type u))).prod
    (CategoryTheory.Functor.equiv (C := Type u)).symm).trans
    (Sum.functorEquiv (Paths (Phase R)) (Discrete (PUnit.{u+1})) (Type u)).symm

/-- The fixed observation functor runs the original atomic ledger and records the parameter type. -/
def ledgerObservation : LedgerExecution R ⥤ Type u :=
  (joinLedgerActions R).functor.obj (atomicAction R, Parameters R)

/-- The genuine Part I model category with the observation reduct of this execution fixed. -/
abbrev PhaseLedgerPartIModels := Protocol.Models (ledgerObservation R)

/-- The original pair of records is exactly a protocol on the joined execution. -/
def ledgerProtocolEquiv : NamedPhaseModels R ≌ Protocol (ledgerObservation R) :=
  (pairOverEquiv (atomicAction R) (Parameters R : Type u)).trans
    (Over.postEquiv (X := (atomicAction R, (Parameters R : Type u))) (joinLedgerActions R))

/-- Interpret the original records and all their arrows by the Part I protocol-model isomorphism. -/
def phaseLedgerPartIEquiv : NamedPhaseModels R ≌ PhaseLedgerPartIModels R :=
  (ledgerProtocolEquiv R).trans (Cat.equivOfIso (Protocol.modelIso (ledgerObservation R)))

/-- The model at a candidate has its original phase carriers and its named parameter point. -/
def namedPhasePartIModel (p : Candidate R) : PhaseLedgerPartIModels R :=
  (phaseLedgerPartIEquiv R).functor.obj (namedPhaseModel R p)

/-- The fixed endpoint is the image of the two identity readouts of the original ledger. -/
def fixedLedgerPartIModel : PhaseLedgerPartIModels R :=
  (phaseLedgerPartIEquiv R).functor.obj (fixedLedgerModel R)

/-- The structural map of Part I reads the actual phase projection and parameter point. -/
def namedPhasePartIChange (p : Candidate R) : namedPhasePartIModel R p ⟶ fixedLedgerPartIModel R :=
  (phaseLedgerPartIEquiv R).functor.map (namedPhaseChange R p)

/-- The model's operation on every typed phase path evaluates the original execution. -/
theorem partI_phase_path_apply (p : Candidate R) {s t : Phase R} (w : Quiver.Path s t)
    (x : (system R p.val).State s) (h : ((system R p.val).run w x).Dom) :
    Protocol.symbolValue (namedPhasePartIModel R p).model.obj
      (.step ((Sum.inl_ (Paths (Phase R)) (Discrete (PUnit.{u+1}))).map
        (show (Paths.of (Phase R)).obj s ⟶ (Paths.of (Phase R)).obj t from w))) x =
      ((system R p.val).run w x).get h :=
  phaseAction_map_eq_run R p w x h

/-- The observation at a phase is the original projection of the phase carrier. -/
theorem partI_phase_observation (p : Candidate R) (s : Phase R) (x : (system R p.val).State s) :
    Protocol.symbolValue (namedPhasePartIModel R p).model.obj
      (.readout (.inl ((Paths.of (Phase R)).obj s))) x =
      (projection R p.val).mapState s x :=
  rfl

/-- The parameter vertex reads the independently named triple. -/
theorem partI_parameter_observation (p : Candidate R) :
    Protocol.symbolValue (namedPhasePartIModel R p).model.obj
      (.readout (ledgerParameterVertex R)) PUnit.unit = p.val :=
  rfl

/-- No state component is changed by the comparison with Part I. -/
theorem partI_comparison_phase_apply {A B : NamedPhaseModels R} (f : A ⟶ B)
    (i : Paths (Phase R)) (x : A.1.left.obj i) :
    ((phaseLedgerPartIEquiv R).functor.map f).val.hom.hom.onSort (.inl (.inl i)) x =
      f.1.left.app i x :=
  rfl

/-- The comparison on the parameter carrier is also the original map. -/
theorem partI_comparison_parameter_apply {A B : NamedPhaseModels R} (f : A ⟶ B)
    (x : A.2.left) :
    ((phaseLedgerPartIEquiv R).functor.map f).val.hom.hom.onSort
      (.inl (ledgerParameterVertex R)) x = f.2.left x :=
  rfl

/-- The phase component of the actual Part I semantic change is the original state projection. -/
theorem partI_change_phase_apply (p : Candidate R) (s : Phase R) (x : (system R p.val).State s) :
    (namedPhasePartIChange R p).val.hom.hom.onSort
      (.inl (.inl ((Paths.of (Phase R)).obj s))) x = (projection R p.val).mapState s x :=
  rfl

/-- At the parameter vertex the actual semantic change sends the named point to its triple. -/
theorem partI_change_parameter_apply (p : Candidate R) :
    (namedPhasePartIChange R p).val.hom.hom.onSort (.inl (ledgerParameterVertex R)) PUnit.unit =
      p.val :=
  rfl

/-- Distinct named parameter triples cannot be identified by a genuine structural comparison. -/
theorem partI_parameters_eq {p q : Candidate R}
    (f : namedPhasePartIModel R p ⟶ namedPhasePartIModel R q) : p.val = q.val := by
  obtain ⟨g, _⟩ := (phaseLedgerPartIEquiv R).functor.map_surjective f
  exact namedPhase_parameters_eq R g

/-- The admitted-record comparison functor sends the original squares to Part I changes. -/
def finishPartIChangeFunctor : FinishAdmitted R ⥤ ChangeGroupoid (PhaseLedgerPartIModels R) :=
  finishChangeFunctor R ⋙ mapChanges (phaseLedgerPartIEquiv R).functor

/-- The same concrete semantic map is the change of Construction 7.4 in the Part I category. -/
theorem finishPartIChange_obj (x : FinishAdmitted R) :
    (finishPartIChangeFunctor R).obj x =
      change (PhaseLedgerPartIModels R) (namedPhasePartIChange R (x.toCandidate R)) :=
  rfl

/-- The fixed target is read through the same semantic comparison functor. -/
theorem finishPartIChange_target :
    finishPartIChangeFunctor R ⋙ target (PhaseLedgerPartIModels R) =
      (finishChangeFunctor R ⋙ target (NamedPhaseModels R)) ⋙ (phaseLedgerPartIEquiv R).functor.core :=
  rfl

end SHIGURE.ConstrainedChanges.PhaseLedger
