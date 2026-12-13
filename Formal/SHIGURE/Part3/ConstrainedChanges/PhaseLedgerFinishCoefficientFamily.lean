import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerFinishLocalization
import Formal.SHIGURE.Part3.ConstrainedChanges.EquivalentFiberFamily

/-! # Coherent coefficient change of the original finish fibers

The fixed ledger has only its identity automorphism. An evaluation
identification lies in a discrete category. These facts make the record
determine both fiber witnesses and every comparison.
-/

universe u v w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

/-- When the gluing isomorphism is unique, equality of both projections suffices to compare
transported objects of Construction 8.8. -/
private theorem pullbackObjectEq
    {A : Type u} {B : Type v} {C : Type w}
    [Category* A] [Category* B] [Category* C]
    {F : A ⥤ C} {G : B ⥤ C} {x y : CategoricalPullback F G}
    (first : x.fst = y.fst) (second : x.snd = y.snd)
    (uniq : Subsingleton (F.obj x.fst ≅ G.obj x.snd)) : x = y := by
  rcases x with ⟨a, b, i⟩
  rcases y with ⟨a', b', j⟩
  dsimp at first second uniq
  subst a'
  subst b'
  cases uniq.elim i j
  rfl

variable (R : Type u) [CommRing R]

/-- Both fixed readouts are terminal in their slices, forcing the ledger identification of Example
8.15 to be unique. -/
private theorem fixedLedgerCore_hom_eq
    (f g : (⟨fixedLedgerModel R⟩ : ModelGroupoid (NamedPhaseModels R)) ⟶ ⟨fixedLedgerModel R⟩) :
    f = g :=
  Core.hom_ext (Prod.hom_ext (Over.mkIdTerminal.hom_ext f.iso.hom.1 g.iso.hom.1)
    (Over.mkIdTerminal.hom_ext f.iso.hom.2 g.iso.hom.2))

/-- At an admitted record the actual endpoint identification is the unique marked one. -/
theorem finishEndpoint_identification (x : FinishEndpoint R) :
    x.iso = (show (⟨fixedLedgerModel R⟩ : ModelGroupoid (NamedPhaseModels R)) ≅
      ⟨fixedLedgerModel R⟩ from CategoryTheory.Iso.refl _) :=
  Iso.ext (fixedLedgerCore_hom_eq R _ _)

/-- The record determines the endpoint object, including its specified isomorphism. -/
theorem finishEndpoint_object_ext {x y : FinishEndpoint R} (h : x.fst = y.fst) : x = y :=
  pullbackObjectEq h (Subsingleton.elim _ _)
    ⟨fun f g => Iso.ext (fixedLedgerCore_hom_eq R f.hom g.hom)⟩

/-- The actual evaluation identification equates the named coordinates with the open value. -/
theorem finishUnit_identification_values (x : FinishUnitFiber R) :
    ((x.fst.fst.toCandidate R).val.delta, (x.fst.fst.toCandidate R).val.mu) = x.snd.as.val :=
  Discrete.eq_of_hom x.iso.hom

/-- The record determines both identifications in the unit fiber. -/
theorem finishUnit_object_ext {x y : FinishUnitFiber R} (h : x.fst.fst = y.fst.fst) : x = y := by
  have he := finishEndpoint_object_ext R h
  have hs : x.snd.as = y.snd.as := Subtype.ext
    ((finishUnit_identification_values R x).symm.trans
      ((congrArg (fun z : FinishAdmitted R => ((z.toCandidate R).val.delta, (z.toCandidate R).val.mu)) h).trans
        (finishUnit_identification_values R y)))
  exact pullbackObjectEq he (congrArg Discrete.mk hs)
    ⟨fun f g => Iso.ext (Subsingleton.elim _ _)⟩

/-- Use uniqueness of comparisons fixing the named coordinates in Example 8.15 to compare arrows of
admitted records. -/
private theorem admittedHom_eq {x y : FinishAdmitted R} (f g : x ⟶ y) : f = g :=
  ObjectProperty.hom_ext (finishAdmissible R finishRuleShape.outputType)
    ((inferInstanceAs (Subsingleton (FinishComparison R x.obj y.obj))).elim f.hom g.hom)

/-- For the fixed target in Example 8.15, uniqueness of record comparisons and of point maps
determines each endpoint arrow. -/
private theorem finishEndpointHom_eq {x y : FinishEndpoint R} (f g : x ⟶ y) : f = g :=
  CategoricalPullback.hom_ext (admittedHom_eq R f.fst g.fst) (Subsingleton.elim _ _)

/-- Use discreteness of the selected unit values and uniqueness of endpoint arrows to check
coefficient coherence in Example 8.15. -/
private theorem finishUnitHom_eq {x y : FinishUnitFiber R} (f g : x ⟶ y) : f = g :=
  CategoricalPullback.hom_ext (finishEndpointHom_eq R f.fst g.fst) (Subsingleton.elim _ _)

variable {S T : Type u} [CommRing S] [CommRing T]

/-- Coefficient change on the old fixed-target fiber has its actual unit. -/
theorem finishEndpointBaseChange_id :
    finishEndpointBaseChange R (RingHom.id R) = 𝟭 (FinishEndpoint R) := by
  refine CategoryTheory.Functor.ext (fun x => finishEndpoint_object_ext R ?_) (h_map := ?_)
  · exact congrArg (fun F : FinishAdmitted R ⥤ FinishAdmitted R => F.obj x.fst)
      (finishAdmittedBaseChange_id R)
  · intros
    apply finishEndpointHom_eq R

/-- Coefficient change on the old fixed-target fiber composes on every comparison. -/
theorem finishEndpointBaseChange_comp (f : R →+* S) (g : S →+* T) :
    finishEndpointBaseChange R (g.comp f) =
      finishEndpointBaseChange R f ⋙ finishEndpointBaseChange S g := by
  refine CategoryTheory.Functor.ext (fun x => finishEndpoint_object_ext T ?_) (h_map := ?_)
  · exact congrArg (fun F : FinishAdmitted R ⥤ FinishAdmitted T => F.obj x.fst)
      (finishAdmittedBaseChange_comp R f g)
  · intros
    apply finishEndpointHom_eq T

/-- Coefficient change on the old conditional fiber has its actual unit. -/
theorem finishUnitBaseChange_id :
    finishUnitBaseChange R (RingHom.id R) = 𝟭 (FinishUnitFiber R) := by
  refine CategoryTheory.Functor.ext (fun x => finishUnit_object_ext R ?_) (h_map := ?_)
  · rw [finishUnitBaseChange_admitted]
    exact congrArg (fun F : FinishAdmitted R ⥤ FinishAdmitted R => F.obj x.fst.fst)
      (finishAdmittedBaseChange_id R)
  · intros
    apply finishUnitHom_eq R

/-- Coefficient change on the old conditional fiber composes on every comparison. -/
theorem finishUnitBaseChange_comp (f : R →+* S) (g : S →+* T) :
    finishUnitBaseChange R (g.comp f) =
      finishUnitBaseChange R f ⋙ finishUnitBaseChange S g := by
  refine CategoryTheory.Functor.ext (fun x => finishUnit_object_ext T ?_) (h_map := ?_)
  · change ((finishUnitBaseChange R (g.comp f)).obj x).fst.fst =
      ((finishUnitBaseChange S g).obj ((finishUnitBaseChange R f).obj x)).fst.fst
    rw [finishUnitBaseChange_admitted, finishUnitBaseChange_admitted, finishUnitBaseChange_admitted]
    exact congrArg (fun F : FinishAdmitted R ⥤ FinishAdmitted T => F.obj x.fst.fst)
      (finishAdmittedBaseChange_comp R f g)
  · intros
    apply finishUnitHom_eq T

/-- The transported unit value is obtained by mapping the actual original value. -/
theorem finishUnitBaseChange_value (f : R →+* S) (x : FinishUnitFiber R) :
    ((finishUnitBaseChange R f).obj x).snd.as.val = (f x.snd.as.val.1, f x.snd.as.val.2) :=
  congrArg (fun z : R × R => (f z.1, f z.2)) (finishUnit_identification_values R x)

/-- The strict coefficient diagram of old fixed-target fibers. -/
def finishEndpointCoefficientDiagram : CommRingCat.{u} ⥤ Cat where
  obj A := Cat.of (FinishEndpoint A)
  map {A _B} f := (finishEndpointBaseChange A f.hom).toCatHom
  map_id A := congrArg CategoryTheory.Functor.toCatHom (finishEndpointBaseChange_id A)
  map_comp {A _B _C} f g := congrArg CategoryTheory.Functor.toCatHom
    (finishEndpointBaseChange_comp A f.hom g.hom)

/-- The strict coefficient diagram of old evaluated fibers. -/
def finishUnitCoefficientDiagram : CommRingCat.{u} ⥤ Cat where
  obj A := Cat.of (FinishUnitFiber A)
  map {A _B} f := (finishUnitBaseChange A f.hom).toCatHom
  map_id A := congrArg CategoryTheory.Functor.toCatHom (finishUnitBaseChange_id A)
  map_comp {A _B _C} f g := congrArg CategoryTheory.Functor.toCatHom
    (finishUnitBaseChange_comp A f.hom g.hom)

end SHIGURE.ConstrainedChanges.PhaseLedger
