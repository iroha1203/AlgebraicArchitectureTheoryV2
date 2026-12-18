import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolZero

/-! # The actual induced map on degree-zero cohomology in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Milnor
namespace Pair
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)

variable {C D : Type} [AddCommGroup C] [AddCommGroup D]
  (g : C →+ D) (a : A →+ C) (b : B →+ D) (h : ∀ x, g (a x) = b (f x))

/-- The degree-zero map of a commuting square acts by the original
homomorphism on the kernel coordinates. -/
theorem kernel_map (q : (complex f).homology 0) :
    (kernel g (homologyMap (regrade.map (Two.map f g a b h)) 0 q)).val =
      a (kernel f q).val := by
  obtain ⟨x,rfl⟩ := project_onto (complex f) 0 q
  rw [project_map,kernel_project,kernel_project]
  exact congrArg (fun c : ULift.{0} C => c.down)
    (coordinates_apply (Two.map f g a b h) (a := 0) (b := 0) rfl x.val)

end Pair

end SHIGURE.Protocol
