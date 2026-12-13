import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedPathTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeStateTransportExamples

/-! # Native coefficient paths retain independent original witnesses

The original Boolean projection is a noninvertible Part I model arrow.
Two independent Boolean witnesses lie over that same arrow. Actual set
coefficient transport preserves the original whole state and both witnesses;
it cannot identify their paths by a decorated comparison.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeDecoratedPathExamples

open CategoryTheory SHIGURE.SemanticChanges NativeDecoratedTransport NativeTransportExamples
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The actual constant-coefficient set-mode functor, including its native unit. -/
def coefficient : TotalModel.{0} ⥤ TotalModel.{0} :=
  totalCoefficientMap (setCoefficientFamily (Discrete.{0} PUnit.{1}))
    (𝟙 (Discrete.mk PUnit.unit))

/-- Independent original witness values at every actual native semantic change. -/
def targetMarks : Pseudofunctor (LocallyDiscrete (ChangeGroupoid TotalModel.{0})ᵒᵖ) Cat :=
  ((Functor.const _).obj (Cat.of (Discrete Bool))).toPseudoFunctor'

/-- The original source witness family is reindexed by the actual native coefficient action. -/
def sourceMarks := (mapChanges coefficient).op.toPseudoFunctor.comp targetMarks

/-- The primitive witness transformation is the identity on those original witness values. -/
def parameters : sourceMarks ⟶ (mapChanges coefficient).op.toPseudoFunctor.comp targetMarks := 𝟙 _

/-- The original projection and its independently supplied witness enter the native admitted rules. -/
def rule (b : Bool) : (show ObjectProperty (Records sourceMarks) from fun _ => True).FullSubcategory :=
  ⟨setPrimitiveRecord (Interpretation.identity theory) source target
    (fun _ z => z.1) projection_preserves sourceMarks ⟨b⟩, trivial⟩

/-- Its genuine one-edge path keeps the independently chosen source and target models. -/
def path (b : Bool) : GeneralChangePath (readout sourceMarks (fun _ => True)) 1 where
  vertex q := if q = 0 then ⟨TotalModel.ofModel theory source⟩ else ⟨TotalModel.ofModel theory target⟩
  edge _ := rule b
  sourceIso q := by
    have hq : q = 0 := Subsingleton.elim _ _
    subst q
    exact Iso.refl _
  targetIso q := by
    have hq : q = 0 := Subsingleton.elim _ _
    subst q
    exact Iso.refl _

/-- Actual coefficient transport is constructed from the original parameter transformation. -/
def action := NativeDecoratedPaths.map coefficient sourceMarks targetMarks parameters
  (fun _ => True) (fun _ => True) (fun _ _ => trivial) 1

/-- The coefficient image retains the full original Boolean witness. -/
theorem mapped_original_witness (b : Bool) :
    (((action.obj (path b)).edge 0).obj.of.fiber).as = b := rfl

/-- Every original carrier state of the noninvertible semantic projection is
mapped by the actual native coefficient functor. -/
theorem mapped_original_state (b : Bool) :
    ((readout targetMarks (fun _ => True)).obj ((action.obj (path b)).edge 0)).of.hom =
      coefficient.map (setPrimitiveState (Interpretation.identity theory) source target
        (fun _ z => z.1) projection_preserves) := rfl

/-- The original projection has two distinct source points with the same visible value. -/
theorem original_state_not_injective :
    ¬ Function.Injective (fun z : Bool × Bool => z.1) := by
  intro inj
  have impossible : (false, false) = (false, true) := inj rfl
  exact Bool.false_ne_true (congrArg Prod.snd impossible)

/-- An original witnessed comparison cannot change false into true. -/
theorem original_paths_no_comparison : ¬ Nonempty (path false ⟶ path true) := by
  rintro ⟨γ⟩
  have impossible := Discrete.eq_of_hom (γ.edge 0).hom.iso.hom.fiber
  change false = true at impossible
  exact Bool.false_ne_true impossible

/-- The actual coefficient image still distinguishes the two original witnesses. -/
theorem mapped_paths_no_comparison :
    ¬ Nonempty (action.obj (path false) ⟶ action.obj (path true)) := by
  rintro ⟨γ⟩
  have impossible := Discrete.eq_of_hom (γ.edge 0).hom.iso.hom.fiber
  change false = true at impossible
  exact Bool.false_ne_true impossible

end SHIGURE.ConstrainedChanges.NativeDecoratedPathExamples
