import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalZeroFiber

/-! # Descent for sections in the kernel -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] {M E Q : Cᵒᵖ ⥤ Ab.{max u v}}
  {X Y : Cᵒᵖ} (π : E ⟶ Q)

/-- The same kernel as a subfunctor of the underlying sets. -/
def kernelSet : Subfunctor (E ⋙ forget Ab) where
  obj X := {x | π.app X x = 0}
  map f := by
    intro x hx
    change π.app _ (E.map f x) = 0
    rw [NatTrans.naturality_apply,show π.app _ x = 0 from hx,map_zero]

/-- The kernel in (12.6) is a sheaf since zero can be checked locally in the target. -/
theorem zeroFiber_sheaf (J : GrothendieckTopology C)
    (hE : Presheaf.IsSheaf J (E ⋙ forget Ab)) (hQ : Presheaf.IsSheaf J (Q ⋙ forget Ab)) :
    Presheaf.IsSheaf J (zeroFiber π ⋙ forget Ab) := by
  rw [isSheaf_iff_isSheaf_of_type] at hE hQ ⊢
  change Presieve.IsSheaf J (kernelSet π).toFunctor
  rw [(kernelSet π).isSheaf_iff hE]
  intro X x h
  change π.app X x = 0
  apply (hQ _ h).isSeparatedFor.ext
  intro V f hf
  change Q.map f.op (π.app X x) = Q.map f.op 0
  rw [← NatTrans.naturality_apply,map_zero]
  exact hf

end SHIGURE.Conormal
