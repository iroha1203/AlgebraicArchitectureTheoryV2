import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveFixedDiagramCompletion
import Mathlib.CategoryTheory.Equivalence

/-! # Explicit inverse functors from whole diagram recovery

Theorem 8.12's inverses read original component data. This file uses the
existing induced category and a previously constructed whole-object recovery
to transport every comparison. Fixed-theory recovery below supplies that
recovery by reading all original primitive data; it is not an additional
premise of the completed fixed-theory theorem.
-/

universe a c hc j hj k hk u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory

variable {A : Type a} {C : Type c} [Category.{hc} C]
  (evaluate : A → C) (read : C → A) (recover : ∀ X, evaluate (read X) ≅ X)

/-- Transport every original comparison along the two whole-object recovery isomorphisms. -/
def inducedDiagramRecoveryInverse : C ⥤ InducedCategory C evaluate where
  obj := read
  map {X Y} f := InducedCategory.homMk ((recover X).hom ≫ f ≫ (recover Y).inv)
  map_id X := by
    apply InducedCategory.hom_ext
    change (recover X).hom ≫ (𝟙 X) ≫ (recover X).inv = 𝟙 _
    simp only [CategoryTheory.Category.id_comp, Iso.hom_inv_id]
  map_comp {X Y Z} f g := by
    apply InducedCategory.hom_ext
    change (recover X).hom ≫ (f ≫ g) ≫ (recover Z).inv =
      ((recover X).hom ≫ f ≫ (recover Y).inv) ≫
        ((recover Y).hom ≫ g ≫ (recover Z).inv)
    simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id_assoc]

/-- The unit uses the inverse of the same whole-object recovery, lifted through existing full faithfulness. -/
def inducedDiagramRecoveryUnit :
    𝟭 (InducedCategory C evaluate) ≅
      inducedFunctor evaluate ⋙ inducedDiagramRecoveryInverse evaluate read recover :=
  NatIso.ofComponents
    (fun X => (fullyFaithfulInducedFunctor evaluate).preimageIso
      (X := X) (Y := read (evaluate X)) (recover (evaluate X)).symm) (by
    intro X Y f
    apply InducedCategory.hom_ext
    change f.hom ≫ (recover (evaluate Y)).inv =
      (recover (evaluate X)).inv ≫
        ((recover (evaluate X)).hom ≫ f.hom ≫ (recover (evaluate Y)).inv)
    simp only [Iso.inv_hom_id_assoc])

/-- The counit is precisely the originally constructed whole-object recovery. -/
def inducedDiagramRecoveryCounit :
    inducedDiagramRecoveryInverse evaluate read recover ⋙ inducedFunctor evaluate ≅ 𝟭 C :=
  NatIso.ofComponents recover (by
    intro X Y f
    change ((recover X).hom ≫ f ≫ (recover Y).inv) ≫ (recover Y).hom = (recover X).hom ≫ f
    simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.comp_id])

/-- Explicit inverse evaluation, preserving the chosen original component reader on objects and all maps. -/
def inducedDiagramRecoveryEquivalence : InducedCategory C evaluate ≌ C where
  functor := inducedFunctor evaluate
  inverse := inducedDiagramRecoveryInverse evaluate read recover
  unitIso := inducedDiagramRecoveryUnit evaluate read recover
  counitIso := inducedDiagramRecoveryCounit evaluate read recover
  functor_unitIso_comp X := (recover (evaluate X)).inv_hom_id

/-- The entire comparison map survives an equivalence round trip with its original endpoint unit transports. -/
theorem diagramEquivalence_hom_roundtrip {D : Type*} [Category* D] {E : Type*} [Category* E]
    (e : D ≌ E) {X Y : D} (f : X ⟶ Y) :
    (e.unitIso.app X).hom ≫ e.inverse.map (e.functor.map f) ≫ (e.unitIso.app Y).inv = f := by
  have h := e.unitIso.hom.naturality f
  simp only [Functor.id_map, Functor.comp_map] at h
  calc
    _ = ((e.unitIso.app X).hom ≫ e.inverse.map (e.functor.map f)) ≫ (e.unitIso.app Y).inv :=
      (CategoryTheory.Category.assoc _ _ _).symm
    _ = (f ≫ (e.unitIso.app Y).hom) ≫ (e.unitIso.app Y).inv :=
      congrArg (fun z : X ⟶ e.inverse.obj (e.functor.obj Y) => z ≫ (e.unitIso.app Y).inv) h.symm
    _ = _ := by rw [CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.comp_id]

/-- Every arbitrary actual comparison is recovered with the same counit on both original endpoints. -/
theorem diagramEquivalence_actual_hom_roundtrip {D : Type*} [Category* D] {E : Type*} [Category* E]
    (e : D ≌ E) {X Y : E} (f : X ⟶ Y) :
    (e.counitIso.app X).inv ≫ e.functor.map (e.inverse.map f) ≫ (e.counitIso.app Y).hom = f := by
  have h := e.counitIso.hom.naturality f
  simp only [Functor.id_map, Functor.comp_map] at h
  have hn := congrArg (fun z : e.functor.obj (e.inverse.obj X) ⟶ Y => (e.counitIso.app X).inv ≫ z) h
  exact hn.trans (Iso.inv_hom_id_assoc (e.counitIso.app X) f)

section FixedTheory
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (T : Theory.{u}) (ι : K ⥤ J) (fixed : K ⥤ Model T)

/-- Theorem 8.12 at a fixed actual theory: the inverse reads every original Structure, H and fixed α component. -/
def primitiveFixedDiagramEvaluationEquivalence :
    PrimitiveFixedCompletion T ι fixed ≌ DiagramCompletion ι fixed :=
  inducedDiagramRecoveryEquivalence (lawfulPrimitiveFixedCompletionEval T ι fixed)
    (readPrimitiveFixedCompletion T ι fixed)
    (fun X => eqToIso (evaluate_readPrimitiveFixedCompletion T ι fixed X))

/-- The actual inverse object's original data is the explicit whole component reader. -/
theorem primitiveFixedDiagramEvaluation_inverse_obj (X : DiagramCompletion ι fixed) :
    (primitiveFixedDiagramEvaluationEquivalence T ι fixed).inverse.obj X =
      readPrimitiveFixedCompletion T ι fixed X := rfl

/-- The explicit inverse's counit retains the whole original completion, including its fixed natural identification. -/
theorem primitiveFixedDiagramEvaluation_counit (X : DiagramCompletion ι fixed) :
    (primitiveFixedDiagramEvaluationEquivalence T ι fixed).counitIso.app X =
      eqToIso (evaluate_readPrimitiveFixedCompletion T ι fixed X) := rfl

/-- Every independent original comparison is restored whole, including all vertex isomorphisms and fixed equations. -/
theorem primitiveFixedDiagramEvaluation_comparison_roundtrip
    {X Y : PrimitiveFixedCompletion T ι fixed} (c : PrimitiveFixedCompletion.Comparison X Y) :
    PrimitiveFixedCompletion.Comparison.ofHom
      (((primitiveFixedDiagramEvaluationEquivalence T ι fixed).unitIso.app X).hom ≫
        (primitiveFixedDiagramEvaluationEquivalence T ι fixed).inverse.map
          ((primitiveFixedDiagramEvaluationEquivalence T ι fixed).functor.map c.toHom) ≫
        ((primitiveFixedDiagramEvaluationEquivalence T ι fixed).unitIso.app Y).inv) = c := by
  rw [diagramEquivalence_hom_roundtrip]
  exact (PrimitiveFixedCompletion.Comparison.homEquiv X Y).symm_apply_apply c

/-- No arbitrary comparison of the actual independent completions is omitted or altered. -/
theorem primitiveFixedDiagramEvaluation_actual_roundtrip
    {X Y : DiagramCompletion ι fixed} (f : X ⟶ Y) :
    ((primitiveFixedDiagramEvaluationEquivalence T ι fixed).counitIso.app X).inv ≫
        (primitiveFixedDiagramEvaluationEquivalence T ι fixed).functor.map
          ((primitiveFixedDiagramEvaluationEquivalence T ι fixed).inverse.map f) ≫
      ((primitiveFixedDiagramEvaluationEquivalence T ι fixed).counitIso.app Y).hom = f :=
  diagramEquivalence_actual_hom_roundtrip (primitiveFixedDiagramEvaluationEquivalence T ι fixed) f

end FixedTheory
end SHIGURE.ConstrainedChanges
