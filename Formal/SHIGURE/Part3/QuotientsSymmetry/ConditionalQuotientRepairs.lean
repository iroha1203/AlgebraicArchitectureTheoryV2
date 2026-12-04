import Formal.SHIGURE.Part3.QuotientsSymmetry.SurjectiveChangeFiber

/-! # Conditional surjective changes classify quotient repairs

Chapter 9.2's final comparison. Strictification computes `q α⁻¹`, while its
source keeps the original `q`, the fixed identification, and the requirement
witness. It recovers every repair and every invertible comparison.

## Implementation notes

The comparison is proved fully faithful and essentially surjective on the
actual categorical pullbacks. Thus no closure-under-replacement premise or
chosen kernel is added to the records. The discrete interval equivalence is
the existing Chapter 9 classification composed with this concrete comparison.
-/

universe u

noncomputable section

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges

variable {E O : Type u} (A : UnarySystem E O) (R : A.State → A.State → Prop)

/-- Chapter 9.2's strictification retains the actual target and computes its source map. -/
def conditionalRepair (x : ConditionalSurjectiveChanges A R) : QuotientRepair A R where
  target := x.fst.fst.obj.of.right
  q := (SurjectiveSourceFiber.strictMap x.fst)
  surjective := (SurjectiveSourceFiber.strictMap_surjective x.fst)
  identifies := conditionalSurjective_identifies A R x

/-- Strictification acts on every comparison by its actual target component. -/
def conditionalRepairFunctor : ConditionalSurjectiveChanges A R ⥤ QuotientRepair A R where
  obj := conditionalRepair A R
  map f :=
    { map := f.fst.fst.hom.iso.hom.right
      over a := congrArg (fun k => k.toFun a)
        (SurjectiveSourceFiber.strictMap_comparison f.fst) }
  map_id _ := by apply QuotientRepair.Hom.ext; rfl
  map_comp _ _ := by apply QuotientRepair.Hom.ext; rfl

/-- All conditional comparisons are invertible, so the actual comparison lands in the core. -/
def conditionalRepairCoreFunctor :
    ConditionalSurjectiveChanges A R ⥤ Core (QuotientRepair A R) :=
  Core.functorToCore (conditionalRepairFunctor A R)

/-- Object API: strictification has the same concrete target as the retained original record. -/
theorem conditionalRepair_target (x : ConditionalSurjectiveChanges A R) :
    (conditionalRepair A R x).target = x.fst.fst.obj.of.right := rfl

/-- Object API: the repaired arrow is the original arrow after the inverse fixed identification. -/
theorem conditionalRepair_q (x : ConditionalSurjectiveChanges A R) :
    (conditionalRepair A R x).q = (SurjectiveSourceFiber.identification x.fst).inv ≫ x.fst.fst.obj.of.hom := rfl

/-- Comparison API: the repaired comparison is exactly the retained target comparison. -/
theorem conditionalRepairCoreFunctor_map {x y : ConditionalSurjectiveChanges A R}
    (f : x ⟶ y) :
    ((conditionalRepairCoreFunctor A R).map f).iso.hom.map =
      f.fst.fst.hom.iso.hom.right := rfl

/-- The source component of a fixed-source comparison is determined by its identifications. -/
theorem surjectiveSourceFiber_hom_ext {x y : SurjectiveSourceFiber A}
    (f g : x ⟶ y)
    (h : f.fst.hom.iso.hom.right = g.fst.hom.iso.hom.right) : f = g := by
  apply CategoricalPullback.hom_ext
  · apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply Arrow.hom_ext
    · apply (cancel_mono y.identification.hom).1
      exact (SurjectiveSourceFiber.comparison_source f).trans
        (SurjectiveSourceFiber.comparison_source g).symm
    · exact h
  · exact Subsingleton.elim _ _

/-- A conditional comparison is completely recovered from its target comparison. -/
theorem conditionalSurjective_hom_ext {x y : ConditionalSurjectiveChanges A R}
    (f g : x ⟶ y)
    (h : f.fst.fst.hom.iso.hom.right = g.fst.fst.hom.iso.hom.right) : f = g := by
  apply CategoricalPullback.hom_ext
  · exact surjectiveSourceFiber_hom_ext A f.fst g.fst h
  · exact Subsingleton.elim _ _

/-- Construction API: recover the original square from a strict-source target comparison. -/
def conditionalSurjectiveComparison {x y : ConditionalSurjectiveChanges A R}
    (β : x.fst.fst.obj.of.right ≅ y.fst.fst.obj.of.right)
    (hβ : (SurjectiveSourceFiber.strictMap x.fst) ≫ β.hom = (SurjectiveSourceFiber.strictMap y.fst)) : x ⟶ y := by
  let ξ := (SurjectiveSourceFiber.identification x.fst) ≪≫ (SurjectiveSourceFiber.identification y.fst).symm
  have square : ξ.hom ≫ y.fst.fst.obj.of.hom = x.fst.fst.obj.of.hom ≫ β.hom := by
    calc
      ξ.hom ≫ y.fst.fst.obj.of.hom = (SurjectiveSourceFiber.identification x.fst).hom ≫ (SurjectiveSourceFiber.strictMap y.fst) := by
        simp only [ξ, Iso.trans_hom, Iso.symm_hom, SurjectiveSourceFiber.strictMap,
          Category.assoc]
      _ = (SurjectiveSourceFiber.identification x.fst).hom ≫ ((SurjectiveSourceFiber.strictMap x.fst) ≫ β.hom) := by rw [hβ]
      _ = x.fst.fst.obj.of.hom ≫ β.hom := by
        simp only [SurjectiveSourceFiber.strictMap, ← Category.assoc, Iso.hom_inv_id,
          Category.id_comp]
  let squareCore : x.fst.fst.obj ⟶ y.fst.fst.obj :=
    ⟨Arrow.isoMk ξ β square⟩
  let f : x.fst ⟶ y.fst := endpointFiberHom surjectiveSource (⟨A⟩ : ModelGroupoid _)
    (ObjectProperty.homMk squareCore) (by
      apply Core.hom_ext
      change ξ.hom ≫ (SurjectiveSourceFiber.identification y.fst).hom = (SurjectiveSourceFiber.identification x.fst).hom
      simp only [ξ, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])
  refine ⟨f, Discrete.eqToHom (Subtype.ext
    (x.snd.as.property.trans y.snd.as.property.symm)), ?_⟩
  exact Subsingleton.elim _ _

/-- Every repair determines a conditional object with its original map and identity identification. -/
def repairConditionalObj (Q : QuotientRepair A R) : ConditionalSurjectiveChanges A R :=
  conditionalSurjectiveObj A R
    (endpointFiberObj surjectiveSource (⟨A⟩ : ModelGroupoid _)
      ⟨⟨Arrow.mk Q.q⟩, Q.surjective⟩ (Iso.refl _)) Q.identifies

/-- The reverse construction retains the original quotient arrow exactly. -/
theorem repairConditionalObj_original_q (Q : QuotientRepair A R) :
    (repairConditionalObj A R Q).fst.fst.obj.of.hom = Q.q := rfl

/-- Forward after reverse is the same concrete repair, including its requirement proof. -/
theorem conditionalRepair_repairConditionalObj (Q : QuotientRepair A R) :
    conditionalRepair A R (repairConditionalObj A R Q) = Q := by
  cases Q
  rfl

/-- The original record is recovered from its strict representative using its exact
fixed identification as the source comparison and identity as the target comparison. -/
def conditionalSurjectiveStrictificationIso (x : ConditionalSurjectiveChanges A R) :
    x ≅ repairConditionalObj A R (conditionalRepair A R x) :=
  asIso (conditionalSurjectiveComparison A R (Iso.refl _) (by
    change (SurjectiveSourceFiber.strictMap x.fst) ≫ 𝟙 _ = 𝟙 A ≫ (SurjectiveSourceFiber.strictMap x.fst)
    rw [Category.comp_id, Category.id_comp]))

/-- The strictification comparison preserves the original quotient target pointwise. -/
theorem conditionalSurjectiveStrictificationIso_target (x : ConditionalSurjectiveChanges A R) :
    (conditionalSurjectiveStrictificationIso A R x).hom.fst.fst.hom.iso.hom.right =
      𝟙 x.fst.fst.obj.of.right := rfl

/-- The comparison to the repair core is fully faithful and essentially surjective. -/
theorem conditionalRepairCoreFunctor_isEquivalence :
    (conditionalRepairCoreFunctor A R).IsEquivalence := by
  refine { faithful := ?_, full := ?_, essSurj := ?_ }
  · constructor
    intro x y f g h
    apply conditionalSurjective_hom_ext A R f g
    exact congrArg (fun k => k.iso.hom.map) h
  · constructor
    intro x y f
    let β : x.fst.fst.obj.of.right ≅ y.fst.fst.obj.of.right :=
      { hom := f.iso.hom.map
        inv := f.iso.inv.map
        hom_inv_id := congrArg QuotientRepair.Hom.map f.iso.hom_inv_id
        inv_hom_id := congrArg QuotientRepair.Hom.map f.iso.inv_hom_id }
    have hβ : (SurjectiveSourceFiber.strictMap x.fst) ≫ β.hom = (SurjectiveSourceFiber.strictMap y.fst) := by
      apply UnarySystem.Hom.ext
      exact funext f.iso.hom.over
    refine ⟨conditionalSurjectiveComparison A R β hβ, ?_⟩
    apply Core.hom_ext
    apply QuotientRepair.Hom.ext
    rfl
  · apply Functor.essSurj_of_surj
    intro Q
    refine ⟨repairConditionalObj A R Q.of, ?_⟩
    change Core.mk (conditionalRepair A R (repairConditionalObj A R Q.of)) = Q
    rw [conditionalRepair_repairConditionalObj]

/-- Chapter 9.2: the full conditional groupoid is equivalent to the actual repair core. -/
def conditionalRepairCoreEquivalence :
    ConditionalSurjectiveChanges A R ≌ Core (QuotientRepair A R) := by
  letI := conditionalRepairCoreFunctor_isEquivalence A R
  exact (conditionalRepairCoreFunctor A R).asEquivalence

/-- The equivalence's unit recovers the original record, fixed identification, and witness. -/
def conditionalRepairRecordRecovery (x : ConditionalSurjectiveChanges A R) :
    x ≅ (conditionalRepairCoreEquivalence A R).inverse.obj
      (Core.mk (conditionalRepair A R x)) :=
  (conditionalRepairCoreEquivalence A R).unitIso.app x

/-- Chapter 9.2's final claim, using the existing interval classification of quotient repairs. -/
def conditionalSurjectiveIntervalEquivalence :
    ConditionalSurjectiveChanges A R ≌ Discrete (RepairInterval A R) :=
  (conditionalRepairCoreEquivalence A R).trans
    (Classical.choice (repair_core_discrete_isEquivalence A R))

end SHIGURE.QuotientsSymmetry
