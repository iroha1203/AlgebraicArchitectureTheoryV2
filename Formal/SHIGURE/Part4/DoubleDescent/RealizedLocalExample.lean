import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalSheaf
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportWitness
import Mathlib.AlgebraicGeometry.Properties

/-! # An allowed sheaf witness with two scalar conditions in Definition 10.7 -/

noncomputable section
namespace SHIGURE.RealizedLocal.Example
open AlgebraicGeometry CategoryTheory SheafGrid SheafSupport.Example SheafBridge PrimitiveLocal
variable {S : Scheme.{0}} (C : Scheme.OpenCover.{0} S) (K : DeclarationCover support)

/-- The supported positive Law at a single vertex. -/
def data : Input (Discrete Unit) (Whole S support) (Double C K) :=
  primitiveInput C K (fun _ _ => witness .truth) (I := fun _ => Unit) (by
    intro _ _
    obtain ⟨i,hi⟩ := K.covers (retained (P := Chapter3.OmittedLaw.presentation) (.sort ()))
    exact ⟨i, Set.singleton_subset_iff.mpr hi⟩)

/-- Inspect one section on the charts of the positive Law. -/
def withSection (g : Γ(S, ⊤)) :=
  (data C K).units C.f (fun x => ⟨C.idx x, C.covers x⟩)
    (Λ := fun _ => Unit) (fun _ _ => g)

/-- The same cells and supported existential witness pass with one and
fail with zero over a nonempty base. -/
theorem contrast [Nonempty S] :
    let Y := (coeffStage C K).restrict.obj (realize (sample S))
    (withSection C K 1).Q ⟨()⟩ Y ∧ ¬ (withSection C K 0).Q ⟨()⟩ Y := by
  letI : Nonempty (⊤ : S.Opens) := ⟨⟨Classical.arbitrary S, trivial⟩⟩
  constructor
  · exact ((withSection C K 1).detect ⟨()⟩ _).mp ⟨(written_contrast S).1, fun _ => isUnit_one⟩
  · intro h
    exact not_isUnit_zero (show IsUnit (0 : Γ(S, ⊤)) from (((withSection C K 0).detect ⟨()⟩ _).mpr h).2 ())

end SHIGURE.RealizedLocal.Example
