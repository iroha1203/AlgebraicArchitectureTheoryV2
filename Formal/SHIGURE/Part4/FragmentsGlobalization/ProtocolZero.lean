import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolPair
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorRepresentatives

/-! # The degree-zero group for the protocol tower in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Milnor
namespace Pair
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)

/-- Zero-cochains killed by the differential, in the original coordinates. -/
def kernelEquiv : Closed (complex f) 0 ≃+ f.ker where
  toFun x := ⟨source f x.val,by
    apply AddMonoidHom.mem_ker.mpr
    rw [← differential,show (complex f).d 0 1 x.val = 0 from x.property,map_zero]⟩
  invFun y := ⟨(source f).symm y.val,by
    change (complex f).d 0 1 ((source f).symm y.val) = 0
    apply (target f).injective
    rw [differential,AddEquiv.apply_symm_apply,AddMonoidHom.mem_ker.mp y.property,map_zero]⟩
  left_inv x := Subtype.ext ((source f).symm_apply_apply _)
  right_inv y := Subtype.ext ((source f).apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add (source f) _ _)

/-- There is no incoming differential contributing nonzero elements. -/
theorem injective : Function.Injective (Milnor.project (complex f) 0) := by
  intro x y h
  obtain ⟨z,hz⟩ := (project_eq _ _ (-1) (by decide) x y).mp h
  haveI := lower f
  rw [Subsingleton.elim z 0,map_zero] at hz
  exact Subtype.ext (sub_eq_zero.mp hz.symm)

/-- Degree-zero cohomology really is the kernel of the row system. -/
def kernel : (complex f).homology 0 ≃+ f.ker :=
  (AddEquiv.ofBijective (Milnor.project (complex f) 0).toAddMonoidHom
    ⟨injective f,project_onto _ _⟩).symm.trans (kernelEquiv f)

/-- Evaluation on a representative. -/
theorem kernel_project (x : Closed (complex f) 0) :
    (kernel f (Milnor.project _ _ x)).val = source f x.val := by
  let e := AddEquiv.ofBijective (Milnor.project (complex f) 0).toAddMonoidHom
    ⟨injective f,project_onto _ _⟩
  change (kernelEquiv f (e.symm (e x))).val = _
  rw [e.symm_apply_apply]
  rfl

end Pair

end SHIGURE.Protocol
