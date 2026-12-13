import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerSingleLedgerFibers
import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerPartICoefficientFamily

/-! # The single-ledger fibers over all coefficient rings

## Implementation notes

Transport the Part I coefficient action across the fixed and conditional
fiber equivalences induced by forgetting the parameter vertex. This reuses
the action on the admitted record and its comparisons as well as the Part I
coherence for the target and evaluation identifications. A direct action on
the single-ledger fibers of Construction 8.8 would repeat the transport of
those identifications and the identity and composition proofs.
`equivalentFiberFamily` and `equivalentFiberRestoration` give the transported
action and its coherent comparison with Part I.
`finishSingleLedgerUnitBaseChange_record` checks agreement with the original
coefficient map on records. The lemmas
`finishSingleLedgerUnitBaseChange_endpoint_iso` and
`finishSingleLedgerUnitBaseChange_value_iso` identify the two transported
isomorphisms.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits SHIGURE.SemanticChanges
open scoped SHIGURE.ConstrainedChanges.PhaseLedger

variable (R : Type u) [CommRing R]

/-- Forgetting the model extension gives the fixed-fiber equivalence. -/
def singleLedgerEndpointEquivalence : FinishPartIEndpoint R ≌ FinishSingleLedgerEndpoint R := by
  letI := forgetPartIEndpointParameters_isEquivalence R
  exact (forgetPartIEndpointParameters R).asEquivalence

/-- Forgetting the model extension gives the conditional-fiber equivalence. -/
def singleLedgerUnitEquivalence : FinishPartIUnitFiber R ≌ FinishSingleLedgerUnitFiber R := by
  letI := forgetPartIUnitParameters_isEquivalence R
  exact (forgetPartIUnitParameters R).asEquivalence

/-- Use the fiber over the single ledger at each commutative ring to receive the coefficient action
of Example 8.15. -/
private abbrev singleEndpoints (A : CommRingCat.{u}) : Cat.{u, u} :=
  Cat.of (FinishSingleLedgerEndpoint A)

/-- Take the single-ledger solutions with δ and μ invertible as the fibers for coefficient transport
in Example 8.15. -/
private abbrev singleUnits (A : CommRingCat.{u}) : Cat.{u, u} :=
  Cat.of (FinishSingleLedgerUnitFiber A)

/-- Invert the endpoint equivalence induced by forgetting the parameter vertex to transfer the Part
I coefficient action in Example 8.15. -/
private def endpointPresentation (A : CommRingCat.{u}) :
    singleEndpoints A ≌ finishPartIEndpointCoefficientFamily.obj ⟨A⟩ := by
  change FinishSingleLedgerEndpoint A ≌ FinishPartIEndpoint A
  exact (singleLedgerEndpointEquivalence A).symm

/-- Use the inverse equivalence on unit fibers to transport the evaluated solutions of Example 8.15
through Part I models. -/
private def unitPresentation (A : CommRingCat.{u}) :
    singleUnits A ≌ finishPartIUnitCoefficientFamily.obj ⟨A⟩ := by
  change FinishSingleLedgerUnitFiber A ≌ FinishPartIUnitFiber A
  exact (singleLedgerUnitEquivalence A).symm

/-- Coefficient change on the genuine fixed single-ledger endpoints. -/
def finishSingleLedgerEndpointFamily :
    Pseudofunctor (LocallyDiscrete CommRingCat.{u}) Cat.{u, u} :=
  equivalentFiberFamily (B := CommRingCat.{u}) finishPartIEndpointCoefficientFamily singleEndpoints endpointPresentation

/-- Coefficient change on the genuine single-ledger conditional solutions. -/
def finishSingleLedgerUnitFamily :
    Pseudofunctor (LocallyDiscrete CommRingCat.{u}) Cat.{u, u} :=
  equivalentFiberFamily (B := CommRingCat.{u}) finishPartIUnitCoefficientFamily singleUnits unitPresentation

/-- Forgetting the model extension is coherent with coefficient identity and composition. -/
def finishSingleLedgerEndpointComparison :
    FamilyComparison finishPartIEndpointCoefficientFamily finishSingleLedgerEndpointFamily :=
  equivalentFiberRestoration (B := CommRingCat.{u})
    finishPartIEndpointCoefficientFamily singleEndpoints endpointPresentation

/-- The same coherent comparison acts on the conditional solutions. -/
def finishSingleLedgerUnitComparison :
    FamilyComparison finishPartIUnitCoefficientFamily finishSingleLedgerUnitFamily :=
  equivalentFiberRestoration (B := CommRingCat.{u}) finishPartIUnitCoefficientFamily singleUnits unitPresentation

variable {S T : Type u} [CommRing S] [CommRing T]

/-- Coefficient change on all single-ledger endpoint objects and comparisons. -/
def finishSingleLedgerEndpointBaseChange (f : R →+* S) :
    FinishSingleLedgerEndpoint R ⥤ FinishSingleLedgerEndpoint S :=
  (singleLedgerEndpointEquivalence R).inverse ⋙ finishPartIEndpointBaseChange R f ⋙
    forgetPartIEndpointParameters S

/-- Coefficient change on all single-ledger conditional objects and comparisons. -/
def finishSingleLedgerUnitBaseChange (f : R →+* S) :
    FinishSingleLedgerUnitFiber R ⥤ FinishSingleLedgerUnitFiber S :=
  (singleLedgerUnitEquivalence R).inverse ⋙ finishPartIUnitBaseChange R f ⋙ forgetPartIUnitParameters S

/-- The single-ledger endpoint action is the map of the coherent coefficient family. -/
theorem finishSingleLedgerEndpointBaseChange_family (f : R →+* S) :
    (finishSingleLedgerEndpointFamily.map (CommRingCat.ofHom f).toLoc).toFunctor =
      finishSingleLedgerEndpointBaseChange R f := rfl

/-- The single-ledger conditional action is the map of the coherent coefficient family. -/
theorem finishSingleLedgerUnitBaseChange_family (f : R →+* S) :
    (finishSingleLedgerUnitFamily.map (CommRingCat.ofHom f).toLoc).toFunctor =
      finishSingleLedgerUnitBaseChange R f := rfl

/-- Forgetting the extra vertex commutes with coefficient change on every endpoint comparison. -/
def forgetPartIEndpointParameters_baseChange (f : R →+* S) :
    finishPartIEndpointBaseChange R f ⋙ forgetPartIEndpointParameters S ≅
      forgetPartIEndpointParameters R ⋙ finishSingleLedgerEndpointBaseChange R f :=
  finishSingleLedgerEndpointComparison.naturality (CommRingCat.ofHom f)

/-- Forgetting the extra vertex commutes with coefficient change on every conditional comparison. -/
def forgetPartIUnitParameters_baseChange (f : R →+* S) :
    finishPartIUnitBaseChange R f ⋙ forgetPartIUnitParameters S ≅
      forgetPartIUnitParameters R ⋙ finishSingleLedgerUnitBaseChange R f :=
  finishSingleLedgerUnitComparison.naturality (CommRingCat.ofHom f)

/-- The endpoint unit law uses the same comparison as the extended family. -/
def finishSingleLedgerEndpointBaseChange_id :
    finishSingleLedgerEndpointBaseChange R (RingHom.id R) ≅ 𝟭 (FinishSingleLedgerEndpoint R) :=
  equivalentFiberUnit (B := CommRingCat.{u})
    finishPartIEndpointCoefficientFamily singleEndpoints endpointPresentation (CommRingCat.of R)

/-- The endpoint composition law uses the same comparison as the extended family. -/
def finishSingleLedgerEndpointBaseChange_comp (f : R →+* S) (g : S →+* T) :
    finishSingleLedgerEndpointBaseChange R (g.comp f) ≅
      finishSingleLedgerEndpointBaseChange R f ⋙ finishSingleLedgerEndpointBaseChange S g :=
  equivalentFiberComposition (B := CommRingCat.{u})
    finishPartIEndpointCoefficientFamily singleEndpoints endpointPresentation
    (CommRingCat.ofHom f) (CommRingCat.ofHom g)

/-- The conditional unit law uses the same comparison as the extended family. -/
def finishSingleLedgerUnitBaseChange_id :
    finishSingleLedgerUnitBaseChange R (RingHom.id R) ≅ 𝟭 (FinishSingleLedgerUnitFiber R) :=
  equivalentFiberUnit (B := CommRingCat.{u})
    finishPartIUnitCoefficientFamily singleUnits unitPresentation (CommRingCat.of R)

/-- The conditional composition law uses the same comparison as the extended family. -/
def finishSingleLedgerUnitBaseChange_comp (f : R →+* S) (g : S →+* T) :
    finishSingleLedgerUnitBaseChange R (g.comp f) ≅
      finishSingleLedgerUnitBaseChange R f ⋙ finishSingleLedgerUnitBaseChange S g :=
  equivalentFiberComposition (B := CommRingCat.{u}) finishPartIUnitCoefficientFamily singleUnits unitPresentation
    (CommRingCat.ofHom f) (CommRingCat.ofHom g)

/-- The fixed single-ledger identification is the image of the transported extended identification. -/
theorem finishSingleLedgerEndpointBaseChange_iso (f : R →+* S) (x : FinishSingleLedgerEndpoint R) :
    ((finishSingleLedgerEndpointBaseChange R f).obj x).iso =
      forgetPartIEndpointIdentification S
        ((finishPartIEndpointBaseChange R f).obj ((singleLedgerEndpointEquivalence R).inverse.obj x)) :=
  rfl

/-- The conditional single-ledger solution carries the corresponding transported endpoint iso. -/
theorem finishSingleLedgerUnitBaseChange_endpoint_iso (f : R →+* S) (x : FinishSingleLedgerUnitFiber R) :
    ((finishSingleLedgerUnitBaseChange R f).obj x).fst.iso =
      forgetPartIEndpointIdentification S
        ((finishPartIUnitBaseChange R f).obj ((singleLedgerUnitEquivalence R).inverse.obj x)).fst :=
  rfl

/-- The conditional single-ledger solution carries the same transported evaluation iso. -/
theorem finishSingleLedgerUnitBaseChange_value_iso (f : R →+* S) (x : FinishSingleLedgerUnitFiber R) :
    let y := (finishPartIUnitBaseChange R f).obj ((singleLedgerUnitEquivalence R).inverse.obj x)
    (show (finishPartICoefficientEvaluation S).obj y.fst ≅
        (Discrete.functor (fun e : finishUnitValues S => Discrete.mk e.val)).obj y.snd
      from ((finishSingleLedgerUnitBaseChange R f).obj x).iso) = y.iso :=
  forgetPartIUnitParameters_value_iso S
    ((finishPartIUnitBaseChange R f).obj ((singleLedgerUnitEquivalence R).inverse.obj x))

/-- The evaluation of the single-ledger endpoint commutes with the same mapped coefficients. -/
theorem finishSingleLedgerEvaluation_baseChange (f : R →+* S) :
    finishSingleLedgerEndpointBaseChange R f ⋙ finishSingleLedgerEvaluation S =
      finishSingleLedgerEvaluation R ⋙ finishValueBaseChange R f := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (h_map := ?_)
  · let e := singleLedgerEndpointEquivalence R
    let y := e.inverse.obj x
    have old := congrArg (fun F : FinishPartIEndpoint R ⥤ Discrete (S × S) => (F.obj y).as)
      (finishPartICoefficientEvaluation_baseChange R f)
    have h := Discrete.eq_of_hom ((finishSingleLedgerEvaluation R).map (e.counitIso.app x).hom)
    apply congrArg Discrete.mk
    exact old.trans (congrArg (fun z : R × R => (f z.1, f z.2)) h)
  · intros
    exact Subsingleton.elim _ _

/-- The unit-fiber record itself is transported by the actual admitted-record coefficient functor. -/
theorem finishSingleLedgerUnitBaseChange_record (f : R →+* S) (x : FinishSingleLedgerUnitFiber R) :
    ((finishSingleLedgerUnitBaseChange R f).obj x).fst.fst =
      (finishAdmittedBaseChange R f).obj x.fst.fst := by
  let e := singleLedgerUnitEquivalence R
  let y := e.inverse.obj x
  have h : y.fst.fst = x.fst.fst :=
    finishAdmitted_eq_of_hom R (e.counitIso.app x).hom.fst.fst
  exact (finishPartIUnitBaseChange_record R f y).trans
    (congrArg (finishAdmittedBaseChange R f).obj h)

/-- The selected unit value is mapped on both coordinates. -/
theorem finishSingleLedgerUnitBaseChange_value (f : R →+* S) (x : FinishSingleLedgerUnitFiber R) :
    ((finishSingleLedgerUnitBaseChange R f).obj x).snd.as.val =
      (f x.snd.as.val.1, f x.snd.as.val.2) := by
  let e := singleLedgerUnitEquivalence R
  let y := e.inverse.obj x
  have h : y.snd.as = x.snd.as := Discrete.eq_of_hom (e.counitIso.app x).hom.snd
  exact (finishPartIUnitBaseChange_value R f y).trans
    (congrArg (fun v : finishUnitValues R => (f v.val.1, f v.val.2)) h)

variable (k : Type u) [CommRing k] [Algebra k R] [Algebra k S]

/-- A localized point gives the corresponding conditional solution over the specified ledger. -/
def finishSingleLedgerUnitPoint (q : UnitCandidateRing k →ₐ[k] R) : FinishSingleLedgerUnitFiber R :=
  (forgetPartIUnitParameters R).obj (finishPartIUnitPoint R k q)

/-- Localized points commute with the coefficient action in the genuine single-ledger fiber. -/
def finishSingleLedgerUnitPoint_natural (f : R →ₐ[k] S) (q : UnitCandidateRing k →ₐ[k] R) :
    finishSingleLedgerUnitPoint S k (f.comp q) ≅
      (finishSingleLedgerUnitBaseChange R f.toRingHom).obj (finishSingleLedgerUnitPoint R k q) :=
  (forgetPartIUnitParameters S).mapIso (finishPartIUnitPoint_natural R k f q) ≪≫
    (forgetPartIUnitParameters_baseChange R f.toRingHom).app (finishPartIUnitPoint R k q)

/-- The affine scheme classifies all changes and their comparisons over the single ledger.

For a point `q`, form `finishEndpointAffinePoint R k q`, apply
`(finishPartIEndpointMap R).obj`, then apply
`(forgetPartIEndpointParameters R).obj`. Both functors retain the admitted
record in `.fst`. The record is written from `finishAffinePointEquiv R k q`,
and `finishAffinePoint_coordinates` reads its three named coordinates as
the evaluations of the original quotient variables at `q`. The lemmas
`finishPartIEndpointMap_iso` and `forgetPartIEndpointParameters_iso`
describe the two steps of the fixed-target identification. -/
theorem finishSingleLedgerEndpoint_affine :
    Nonempty (Discrete (CandidateRing k →ₐ[k] R) ≌ FinishSingleLedgerEndpoint R) := by
  obtain ⟨h⟩ := finishEndpoint_affine R k
  letI := finishPartIEndpointMap_isEquivalence R
  exact ⟨h.trans ((finishPartIEndpointMap R).asEquivalence.trans (singleLedgerEndpointEquivalence R))⟩

/-- Localized points classify all conditional changes and comparisons over the single ledger. -/
theorem finishSingleLedgerUnit_localized_points :
    Nonempty (Discrete (UnitCandidateRing k →ₐ[k] R) ≌ FinishSingleLedgerUnitFiber R) := by
  obtain ⟨h⟩ := finishUnitFiber_localized_points R k
  letI := finishPartIUnitMap_isEquivalence R
  exact ⟨h.trans ((finishPartIUnitMap R).asEquivalence.trans (singleLedgerUnitEquivalence R))⟩

/-- The torus classifies the actual single-ledger conditional groupoid. -/
theorem finishSingleLedgerUnit_torus_points :
    Nonempty (Discrete (TorusRing k →ₐ[k] R) ≌ FinishSingleLedgerUnitFiber R) := by
  obtain ⟨h⟩ := finishUnitFiber_torus_points R k
  letI := finishPartIUnitMap_isEquivalence R
  exact ⟨h.trans ((finishPartIUnitMap R).asEquivalence.trans (singleLedgerUnitEquivalence R))⟩

end SHIGURE.ConstrainedChanges.PhaseLedger
