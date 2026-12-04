import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerOldFixedLawWords
import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerFinishRules

/-! # Fixed-coordinate comparisons of the actual old-law finish records -/

universe u

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory

variable (R : Type u) [CommRing R]

/-- A record writes the named finish on the fixed old-law domain and satisfies the evaluation test. -/
def oldFixedAdmissible (test : Parameters R → Prop) : ObjectProperty (FinishRecord R) :=
  fun x => x.finishPolynomial = (writeFinish R x.parameters).finishPolynomial ∧
    OldFixedLawTotal R x.parameters ∧ test x.parameters

/-- The old-law record executes the original finish on the fixed Busy coordinates. -/
theorem oldFixedAdmissible_finishOp (test : Parameters R → Prop)
    (x : (oldFixedAdmissible R test).FullSubcategory) (z : AmbientBusy R) :
    x.obj.finishOp z = finish R x.obj.parameters z := by
  have eq : x.obj = writeFinish R x.obj.parameters := FinishRecord.ext rfl x.property.1
  exact (congrArg (fun y : FinishRecord R => y.finishOp z) eq).trans
    (writeFinish_finishOp R x.obj.parameters z)

/-- Read the parameters of each record and of each actual fixed-coordinate comparison. -/
def oldFixedRecordReadout (test : Parameters R → Prop) :
    (oldFixedAdmissible R test).FullSubcategory ⥤ Discrete {p : OldFixedCandidate R // test p.val} where
  obj x := Discrete.mk ⟨⟨x.obj.parameters, x.property.2.1⟩, x.property.2.2⟩
  map g := Discrete.eqToHom (Subtype.ext (Subtype.ext
    (congrArg FinishRecord.parameters (FinishComparison.record_eq R g.hom))))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Reading the records is an equivalence, with the displayed finish recovered from each point. -/
noncomputable def oldFixedRecordEquiv (test : Parameters R → Prop) :
    (oldFixedAdmissible R test).FullSubcategory ≌ Discrete {p : OldFixedCandidate R // test p.val} := by
  let F := oldFixedRecordReadout R test
  letI : F.Faithful := ⟨fun {x y} {f g} _ =>
    ObjectProperty.hom_ext (oldFixedAdmissible R test)
      ((inferInstanceAs (Subsingleton (FinishComparison R x.obj y.obj))).elim f.hom g.hom)⟩
  letI : F.Full := ⟨fun {x y} g => by
    have h : x.obj.parameters = y.obj.parameters :=
      congrArg (fun p : {p : OldFixedCandidate R // test p.val} => p.val.val) (Discrete.eq_of_hom g)
    have eq : x.obj = y.obj := FinishRecord.ext h
      (x.property.1.trans ((congrArg (fun p => (writeFinish R p).finishPolynomial) h).trans
        y.property.1.symm))
    exact ⟨eqToHom (ObjectProperty.FullSubcategory.ext eq), Subsingleton.elim _ _⟩⟩
  letI : F.EssSurj := Functor.essSurj_of_surj (F := F) (by
    intro p
    exact ⟨⟨writeFinish R p.as.val.val, rfl, p.as.val.property, p.as.property⟩, rfl⟩)
  letI : F.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact F.asEquivalence

end SHIGURE.ConstrainedChanges.PhaseLedger
