import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily
import Formal.SHIGURE.Part3.QuotientsSymmetry.QuotientRepairs

/-! # Surjective changes with a fixed source identification

Chapter 9.2, comparison with Construction 8.8. All state, operation, and
observation sets are arbitrary small sets; empty state sets are allowed.

## Implementation notes

Admissibility is the actual surjectivity predicate on the core of the arrow
category, independently of any requirement relation. The endpoint fiber and
the conditional fiber are the existing Chapter 8 categorical pullbacks.
Evaluation reads the composite with the inverse of the retained identification,
rather than applying a relation on the fixed source to the unfixed source.
-/

universe u

noncomputable section

namespace SHIGURE.QuotientsSymmetry

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges

variable {E O : Type u}

/-- Chapter 9.2's independent admissibility condition on actual changes. -/
def SurjectiveChangeProperty : ObjectProperty (ChangeGroupoid (UnarySystem E O)) :=
  fun q => Function.Surjective q.of.hom.toFun

/-- All surjective semantic arrows, with all invertible commuting squares. -/
abbrev SurjectiveChanges (E O : Type u) :=
  (SurjectiveChangeProperty (E := E) (O := O)).FullSubcategory

/-- The forgetful functor retains both endpoints and the actual semantic map. -/
abbrev surjectiveChangesForget : SurjectiveChanges E O ⥤ ChangeGroupoid (UnarySystem E O) :=
  (SurjectiveChangeProperty (E := E) (O := O)).ι

/-- Construction 8.8's source endpoint for the independent surjective family. -/
abbrev surjectiveSource : SurjectiveChanges E O ⥤ ModelGroupoid (UnarySystem E O) :=
  surjectiveChangesForget ⋙ source (UnarySystem E O)

/-- Its objects are precisely `(q : A ↠ Q, α : A ≅ S)`, retaining `q` and `α`. -/
abbrev SurjectiveSourceFiber (A : UnarySystem E O) :=
  EndpointFiber surjectiveSource (⟨A⟩ : ModelGroupoid (UnarySystem E O))

namespace SurjectiveSourceFiber

variable {A : UnarySystem E O}

/-- The specified source identification as an isomorphism of semantic models. -/
def identification (x : SurjectiveSourceFiber A) : x.fst.obj.of.left ≅ A :=
  x.iso.hom.iso

/-- The strict source map is computed from the original record and identification. -/
def strictMap (x : SurjectiveSourceFiber A) : A ⟶ x.fst.obj.of.right :=
  x.identification.inv ≫ x.fst.obj.of.hom

/-- The inverse of the fixed identification reaches every original source state. -/
theorem identification_inv_surjective (x : SurjectiveSourceFiber A) :
    Function.Surjective x.identification.inv.toFun := by
  intro z
  refine ⟨x.identification.hom.toFun z, ?_⟩
  exact congrArg (fun h => h.toFun z) x.identification.hom_inv_id

/-- Source replacement stays inside the same independently admissible family. -/
theorem strictMap_surjective (x : SurjectiveSourceFiber A) :
    Function.Surjective x.strictMap.toFun :=
  x.fst.property.comp x.identification_inv_surjective

/-- The original square's source component is constrained by the fixed identification. -/
theorem comparison_source {x y : SurjectiveSourceFiber A} (f : x ⟶ y) :
    f.fst.hom.iso.hom.left ≫ y.identification.hom = x.identification.hom := by
  have h := congrArg (fun k => k.iso.hom)
    (endpointFiber_hom_condition surjectiveSource (⟨A⟩ : ModelGroupoid _) f)
  exact h

/-- In §9.2 the fiber comparison preserves source identifications, so cancelling one gives the
inverse formula for strictification. -/
theorem comparison_inverse_source {x y : SurjectiveSourceFiber A} (f : x ⟶ y) :
    x.identification.inv ≫ f.fst.hom.iso.hom.left = y.identification.inv := by
  apply (cancel_mono y.identification.hom).1
  rw [Category.assoc, comparison_source f, Iso.inv_hom_id, Iso.inv_hom_id]

/-- The comparison equation in the strict-source presentation. -/
theorem strictMap_comparison {x y : SurjectiveSourceFiber A} (f : x ⟶ y) :
    x.strictMap ≫ f.fst.hom.iso.hom.right = y.strictMap := by
  change (x.identification.inv ≫ x.fst.obj.of.hom) ≫ _ =
    y.identification.inv ≫ y.fst.obj.of.hom
  have square := f.fst.hom.iso.hom.w
  change f.fst.hom.iso.hom.left ≫ y.fst.obj.of.hom =
    x.fst.obj.of.hom ≫ f.fst.hom.iso.hom.right at square
  rw [Category.assoc, ← square, ← Category.assoc, comparison_inverse_source f]

/-- The requirement is tested on the fixed source, exactly as in Chapter 9.2. -/
def Identifies (R : A.State → A.State → Prop) (x : SurjectiveSourceFiber A) : Prop :=
  ∀ a b, R a b → x.strictMap.toFun a = x.strictMap.toFun b

/-- Requirement satisfaction is invariant under every comparison, using its inverse too. -/
theorem identifies_iff {R : A.State → A.State → Prop}
    {x y : SurjectiveSourceFiber A} (f : x ⟶ y) : Identifies R x ↔ Identifies R y := by
  have transport : ∀ {x y : SurjectiveSourceFiber A} (f : x ⟶ y),
      Identifies R x → Identifies R y := by
    intro x y f hx a b hab
    have ha := congrArg (fun k => k.toFun a) (strictMap_comparison f)
    have hb := congrArg (fun k => k.toFun b) (strictMap_comparison f)
    exact ha.symm.trans ((congrArg f.fst.hom.iso.hom.right.toFun (hx a b hab)).trans hb)
  exact ⟨transport f, transport (inv f)⟩

end SurjectiveSourceFiber

variable (A : UnarySystem E O) (R : A.State → A.State → Prop)

/-- Chapter 9.2's two-valued evaluation; comparison invariance supplies its functoriality. -/
def surjectiveRequirementEvaluation : SurjectiveSourceFiber A ⥤ Discrete Bool := by
  classical
  exact
    { obj := fun x => ⟨if SurjectiveSourceFiber.Identifies R x then true else false⟩
      map := fun {x y} f => Discrete.eqToHom (by
        change (if SurjectiveSourceFiber.Identifies R x then true else false) =
          (if SurjectiveSourceFiber.Identifies R y then true else false)
        rw [propext (SurjectiveSourceFiber.identifies_iff f)])
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }

/-- Evaluation is one precisely when the fixed-source requirement is satisfied. -/
theorem surjectiveRequirementEvaluation_true_iff (x : SurjectiveSourceFiber A) :
    ((surjectiveRequirementEvaluation A R).obj x).as = true ↔
      SurjectiveSourceFiber.Identifies R x := by
  classical
  change (if SurjectiveSourceFiber.Identifies R x then true else false) = true ↔ _
  by_cases h : SurjectiveSourceFiber.Identifies R x <;> simp [h]

/-- Construction 8.8 with the singleton subset `{1}` of the two-valued evaluations. -/
abbrev ConditionalSurjectiveChanges :=
  ConditionalFiber surjectiveSource (⟨A⟩ : ModelGroupoid (UnarySystem E O))
    (surjectiveRequirementEvaluation A R) ({true} : Set Bool)

/-- The singleton evaluation witness recovers the actual requirement on `q α⁻¹`. -/
theorem conditionalSurjective_identifies (x : ConditionalSurjectiveChanges A R) :
    SurjectiveSourceFiber.Identifies R x.fst := by
  apply (surjectiveRequirementEvaluation_true_iff A R x.fst).1
  exact (Discrete.eq_of_hom x.iso.hom).trans x.snd.as.property

/-- Constructor retaining the original arrow and identification, with the unique accepted value. -/
def conditionalSurjectiveObj (x : SurjectiveSourceFiber A)
    (h : SurjectiveSourceFiber.Identifies R x) : ConditionalSurjectiveChanges A R :=
  ⟨x, ⟨⟨true, rfl⟩⟩, eqToIso (congrArg Discrete.mk
    ((surjectiveRequirementEvaluation_true_iff A R x).2 h))⟩

/-- The accepted object still contains its exact original record and fixed identification. -/
theorem conditionalSurjectiveObj_record (x : SurjectiveSourceFiber A)
    (h : SurjectiveSourceFiber.Identifies R x) :
    (conditionalSurjectiveObj A R x h).fst = x := rfl

end SHIGURE.QuotientsSymmetry
