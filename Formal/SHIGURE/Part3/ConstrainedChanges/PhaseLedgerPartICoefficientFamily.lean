import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerFinishCoefficientFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerPartIFibers

/-! # Coefficient change in the genuine Part I finish fibers

## Implementation notes

The endpoint and unit fiber equivalences transport the coefficient action
already defined on written records, comparisons, and the chosen fiber
identifications to their Part I interpretations. They let
`equivalentFiberFamily` transport the identity and composition comparisons
along with that action, and `equivalentFiberRestoration` makes the interpreting
functors coherent with it. Defining the action directly on the Part I fibers
would require rebuilding the action on model arrows, the fixed-target and
evaluation identifications, and their coherence from the same record maps.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

variable (R : Type u) [CommRing R]

/-- Use the proved endpoint equivalence to transfer coefficient change from the named records of
Example 8.15 to Part I models. -/
private def endpointPartIEquivalence : FinishEndpoint R ≌ FinishPartIEndpoint R := by
  letI := finishPartIEndpointMap_isEquivalence R
  exact (finishPartIEndpointMap R).asEquivalence

/-- Use the equivalence on the fiber where δ and μ are units to transport the Part I solutions of
Example 8.15. -/
private def unitPartIEquivalence : FinishUnitFiber R ≌ FinishPartIUnitFiber R := by
  letI := finishPartIUnitMap_isEquivalence R
  exact (finishPartIUnitMap R).asEquivalence

/-- Regard the fixed-target coefficient diagram of Example 8.15 as a pseudofunctor to transfer its
action to Part I models. -/
private abbrev oldEndpointFamily :=
  CategoryTheory.Functor.toPseudoFunctor' finishEndpointCoefficientDiagram
/-- Use the existing coefficient diagram on the unit locus of Example 8.15 to supply the composition
and unit comparisons for Part I. -/
private abbrev oldUnitFamily :=
  CategoryTheory.Functor.toPseudoFunctor' finishUnitCoefficientDiagram
/-- Use the fixed Part I ledger over each commutative ring as the target for the endpoint fiber of
Example 8.15. -/
private abbrev partIEndpoints (A : CommRingCat.{u}) := Cat.of (FinishPartIEndpoint A)
/-- Take the Part I fiber with δ and μ invertible as the display of solutions in Example 8.15. -/
private abbrev partIUnits (A : CommRingCat.{u}) := Cat.of (FinishPartIUnitFiber A)
/-- Read Part I endpoints back as named records via the inverse equivalence before applying
coefficient change in Example 8.15. -/
private abbrev endpointPresentation (A : CommRingCat.{u}) := (endpointPartIEquivalence A).symm
/-- Read Part I solutions back through the inverse unit fiber equivalence to transport both unit
conditions of Example 8.15. -/
private abbrev unitPresentation (A : CommRingCat.{u}) := (unitPartIEquivalence A).symm

/-- The actual Part I endpoint fibers, with coherent coefficient change. -/
def finishPartIEndpointCoefficientFamily :=
  equivalentFiberFamily oldEndpointFamily partIEndpoints endpointPresentation

/-- The actual Part I evaluated fibers, with coherent coefficient change. -/
def finishPartIUnitCoefficientFamily :=
  equivalentFiberFamily oldUnitFamily partIUnits unitPresentation

/-- The existing endpoint inclusion is a coherent comparison of coefficient families. -/
def finishPartIEndpointCoefficientComparison :
    FamilyComparison oldEndpointFamily finishPartIEndpointCoefficientFamily :=
  equivalentFiberRestoration oldEndpointFamily partIEndpoints endpointPresentation

/-- The existing unit-fiber inclusion is a coherent comparison of coefficient families. -/
def finishPartIUnitCoefficientComparison :
    FamilyComparison oldUnitFamily finishPartIUnitCoefficientFamily :=
  equivalentFiberRestoration oldUnitFamily partIUnits unitPresentation

variable {S T : Type u} [CommRing S] [CommRing T]

/-- Coefficient change acts on every actual Part I endpoint object and comparison. -/
def finishPartIEndpointBaseChange (f : R →+* S) : FinishPartIEndpoint R ⥤ FinishPartIEndpoint S :=
  (endpointPartIEquivalence R).inverse ⋙ finishEndpointBaseChange R f ⋙ finishPartIEndpointMap S

/-- Coefficient change acts on every actual Part I unit object and comparison. -/
def finishPartIUnitBaseChange (f : R →+* S) : FinishPartIUnitFiber R ⥤ FinishPartIUnitFiber S :=
  (unitPartIEquivalence R).inverse ⋙ finishUnitBaseChange R f ⋙ finishPartIUnitMap S

/-- The genuine endpoint base change is the map of the coherent diagram. -/
theorem finishPartIEndpointBaseChange_family (f : R →+* S) :
    (finishPartIEndpointCoefficientFamily.map (CommRingCat.ofHom f).toLoc).toFunctor =
      finishPartIEndpointBaseChange R f := rfl

/-- The genuine unit base change is the map of the coherent diagram. -/
theorem finishPartIUnitBaseChange_family (f : R →+* S) :
    (finishPartIUnitCoefficientFamily.map (CommRingCat.ofHom f).toLoc).toFunctor =
      finishPartIUnitBaseChange R f := rfl

/-- The fixed-target comparison is natural on actual coefficient changes. -/
def finishPartIEndpointBaseChange_natural (f : R →+* S) :
    finishEndpointBaseChange R f ⋙ finishPartIEndpointMap S ≅
      finishPartIEndpointMap R ⋙ finishPartIEndpointBaseChange R f :=
  finishPartIEndpointCoefficientComparison.naturality (CommRingCat.ofHom f)

/-- The conditional comparison is natural on actual coefficient changes. -/
def finishPartIUnitBaseChange_natural (f : R →+* S) :
    finishUnitBaseChange R f ⋙ finishPartIUnitMap S ≅
      finishPartIUnitMap R ⋙ finishPartIUnitBaseChange R f :=
  finishPartIUnitCoefficientComparison.naturality (CommRingCat.ofHom f)

/-- The unit comparison on every actual Part I endpoint. -/
def finishPartIEndpointBaseChange_id :
    finishPartIEndpointBaseChange R (RingHom.id R) ≅ 𝟭 (FinishPartIEndpoint R) :=
  equivalentFiberUnit oldEndpointFamily partIEndpoints endpointPresentation (CommRingCat.of R)

/-- The composite comparison on every actual Part I endpoint. -/
def finishPartIEndpointBaseChange_comp (f : R →+* S) (g : S →+* T) :
    finishPartIEndpointBaseChange R (g.comp f) ≅
      finishPartIEndpointBaseChange R f ⋙ finishPartIEndpointBaseChange S g :=
  equivalentFiberComposition oldEndpointFamily partIEndpoints endpointPresentation
    (CommRingCat.ofHom f) (CommRingCat.ofHom g)

/-- The unit comparison on every actual Part I conditional solution. -/
def finishPartIUnitBaseChange_id :
    finishPartIUnitBaseChange R (RingHom.id R) ≅ 𝟭 (FinishPartIUnitFiber R) :=
  equivalentFiberUnit oldUnitFamily partIUnits unitPresentation (CommRingCat.of R)

/-- The composite comparison on every actual Part I conditional solution. -/
def finishPartIUnitBaseChange_comp (f : R →+* S) (g : S →+* T) :
    finishPartIUnitBaseChange R (g.comp f) ≅
      finishPartIUnitBaseChange R f ⋙ finishPartIUnitBaseChange S g :=
  equivalentFiberComposition oldUnitFamily partIUnits unitPresentation
    (CommRingCat.ofHom f) (CommRingCat.ofHom g)

/-- The carried fixed endpoint identification is the image of the original transported one. -/
theorem finishPartIEndpointBaseChange_iso (f : R →+* S) (x : FinishPartIEndpoint R) :
    ((finishPartIEndpointBaseChange R f).obj x).iso =
      (phaseLedgerPartIEquiv S).core.functor.mapIso
        (((finishEndpointBaseChange R f).obj ((endpointPartIEquivalence R).inverse.obj x)).iso) :=
  rfl

/-- Coefficient change carries the fixed endpoint identification of the actual conditional solution. -/
theorem finishPartIUnitBaseChange_endpoint_iso (f : R →+* S) (x : FinishPartIUnitFiber R) :
    ((finishPartIUnitBaseChange R f).obj x).fst.iso =
      (phaseLedgerPartIEquiv S).core.functor.mapIso
        (((finishUnitBaseChange R f).obj ((unitPartIEquivalence R).inverse.obj x)).fst.iso) :=
  rfl

/-- The value identification on a transported actual solution is the same evaluation map. -/
theorem finishPartIUnitBaseChange_evaluation_iso (f : R →+* S) (x : FinishPartIUnitFiber R) :
    (show (finishCoefficientEvaluation S).obj
        (((finishUnitBaseChange R f).obj ((unitPartIEquivalence R).inverse.obj x)).fst) ≅
        (Discrete.functor (fun e : finishUnitValues S => Discrete.mk e.val)).obj
          (((finishUnitBaseChange R f).obj ((unitPartIEquivalence R).inverse.obj x)).snd)
        from ((finishPartIUnitBaseChange R f).obj x).iso) =
      ((finishUnitBaseChange R f).obj ((unitPartIEquivalence R).inverse.obj x)).iso :=
  rfl

/-- The named two-coordinate evaluation transports by the coefficient homomorphism. -/
def finishValueBaseChange (f : R →+* S) : Discrete (R × R) ⥤ Discrete (S × S) :=
  Discrete.functor (fun x : R × R => Discrete.mk (f x.1, f x.2))

/-- Coefficient change in Part I commutes with the evaluation on all comparisons. -/
theorem finishPartICoefficientEvaluation_baseChange (f : R →+* S) :
    finishPartIEndpointBaseChange R f ⋙ finishPartICoefficientEvaluation S =
      finishPartICoefficientEvaluation R ⋙ finishValueBaseChange R f := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (h_map := ?_)
  · let e := endpointPartIEquivalence R
    let y := e.inverse.obj x
    have h := Discrete.eq_of_hom
      ((finishPartICoefficientEvaluation R).map (e.counitIso.app x).hom)
    change (finishValueBaseChange R f).obj ((finishPartICoefficientEvaluation R).obj (e.functor.obj y)) =
      (finishValueBaseChange R f).obj ((finishPartICoefficientEvaluation R).obj x)
    exact congrArg (fun z : R × R => Discrete.mk (f z.1, f z.2)) h
  · intros
    exact Subsingleton.elim _ _

/-- The counit comparison fixes the admitted record of Example 8.15, so inverse presentation
recovers its original coefficients. -/
private theorem unitPartIRecord (x : FinishPartIUnitFiber R) :
    ((unitPartIEquivalence R).inverse.obj x).fst.fst = x.fst.fst :=
  finishAdmitted_eq_of_hom R (((unitPartIEquivalence R).counitIso.app x).hom.fst.fst)

/-- At every actual conditional object the admissible record maps along the given coefficients. -/
theorem finishPartIUnitBaseChange_record (f : R →+* S) (x : FinishPartIUnitFiber R) :
    ((finishPartIUnitBaseChange R f).obj x).fst.fst =
      (finishAdmittedBaseChange R f).obj x.fst.fst := by
  change ((finishUnitBaseChange R f).obj ((unitPartIEquivalence R).inverse.obj x)).fst.fst =
    (finishAdmittedBaseChange R f).obj x.fst.fst
  rw [finishUnitBaseChange_admitted, unitPartIRecord]

/-- The open-value witness of the actual Part I solution maps coefficientwise. -/
theorem finishPartIUnitBaseChange_value (f : R →+* S) (x : FinishPartIUnitFiber R) :
    ((finishPartIUnitBaseChange R f).obj x).snd.as.val = (f x.snd.as.val.1, f x.snd.as.val.2) := by
  let e := unitPartIEquivalence R
  let y := e.inverse.obj x
  have h : y.snd.as = x.snd.as := Discrete.eq_of_hom (e.counitIso.app x).hom.snd
  calc
    _ = (f y.snd.as.val.1, f y.snd.as.val.2) := finishUnitBaseChange_value R f y
    _ = _ := congrArg (fun v : finishUnitValues R => (f v.val.1, f v.val.2)) h

/-- The original written finish operation commutes with coefficient change in the actual Part I fiber. -/
theorem finishPartIUnitBaseChange_finish (f : R →+* S) (x : FinishPartIUnitFiber R) (z : AmbientBusy R) :
    ((finishPartIUnitBaseChange R f).obj x).fst.fst.obj.finishOp (f z.1, f z.2.1, f z.2.2) =
      (f (x.fst.fst.obj.finishOp z).1, f (x.fst.fst.obj.finishOp z).2) := by
  let y := (unitPartIEquivalence R).inverse.obj x
  have h := finishUnit_baseChange_finish R f y z
  have hy : y.fst.fst = x.fst.fst := unitPartIRecord R x
  rw [hy] at h
  exact h

/-- The original Busy residual commutes with coefficient change in the actual Part I fiber. -/
theorem finishPartIUnitBaseChange_busy (f : R →+* S) (x : FinishPartIUnitFiber R) (z : AmbientBusy R) :
    ((finishPartIUnitBaseChange R f).obj x).fst.fst.obj.residual S (f z.1, f z.2.1, f z.2.2) =
      f (x.fst.fst.obj.residual R z) := by
  let y := (unitPartIEquivalence R).inverse.obj x
  have h := finishUnit_baseChange_busy R f y z
  have hy : y.fst.fst = x.fst.fst := unitPartIRecord R x
  rw [hy] at h
  exact h

variable (k : Type u) [CommRing k] [Algebra k R] [Algebra k S]

/-- A localized point gives the corresponding actual Part I conditional solution. -/
def finishPartIUnitPoint (q : UnitCandidateRing k →ₐ[k] R) : FinishPartIUnitFiber R :=
  (finishPartIUnitMap R).obj (finishUnitObj R (finishUnitPointEquiv R k q))

/-- The localized point and the actual Part I conditional solution use the same base change. -/
def finishPartIUnitPoint_natural (f : R →ₐ[k] S) (q : UnitCandidateRing k →ₐ[k] R) :
    (finishPartIUnitPoint S k (f.comp q)) ≅
      (finishPartIUnitBaseChange R f.toRingHom).obj (finishPartIUnitPoint R k q) :=
  (eqToIso (congrArg (finishPartIUnitMap S).obj (finishUnitFiber_point_natural R k f q))).symm ≪≫
    (finishPartIUnitBaseChange_natural R f.toRingHom).app (finishUnitObj R (finishUnitPointEquiv R k q))

end SHIGURE.ConstrainedChanges.PhaseLedger
