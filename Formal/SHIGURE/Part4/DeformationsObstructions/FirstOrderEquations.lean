import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderTaylor
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderLocal

/-!
# Solving the local equations in the dual numbers

A direction descends if all elements of the defining ideal vanish on
the infinitesimal point. The test on a chosen family uses equality of
localized ideals at the specified point, not global generation.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial Jet RationalPoint
variable {k ι J : Type*} [Field k] [Fintype ι] (x v : ι → k)

/-- Row vectors which kill the direction. -/
def annihilator (v : ι → k) : Submodule k (ι → k) where
  carrier := {w | w ⬝ᵥ v = 0}
  zero_mem' := zero_dotProduct _
  add_mem' := fun {p q} hp hq => (add_dotProduct p q v).trans (by rw [hp, hq, add_zero])
  smul_mem' := fun a p hp => (smul_dotProduct a p v).trans (by rw [hp, smul_zero])

/-- Evaluation in the dual numbers and the intrinsic row ideal have the same kernel. -/
theorem jet_kernel :
    RingHom.ker (aeval (R := k) fun i => jet (x i) (v i)) =
      rowIdeal x (annihilator v) := by
  ext p
  rw [RingHom.mem_ker, taylor, jet_zero]
  rfl

variable (I : Ideal (MvPolynomial ι k)) (f : J → MvPolynomial ι k)
  (hx : I ≤ pointIdeal x)
  (hf : localIdeal x (Ideal.span (Set.range f)) = localIdeal x I)

include hx hf in
omit [Fintype ι] in
/-- Each equation vanishes at the point, even for a merely local family. -/
theorem equation_zero (i : J) : aeval x (f i) = 0 := by
  have h : I ≤ rowIdeal x ⊤ := fun _ hp => ⟨hx hp, Submodule.mem_top⟩
  exact (local_le x hf.le _ h (Ideal.subset_span (Set.mem_range_self i))).1

include hx hf in
/-- A direction annihilates the full defining ideal exactly when the Jacobian
of the chosen local equations annihilates the direction. -/
theorem direction_iff :
    I ≤ RingHom.ker (aeval (R := k) fun i => jet (x i) (v i)) ↔
      (jacobian x f).mulVec v = 0 := by
  rw [jet_kernel]
  constructor
  · intro h
    funext i
    exact (local_le x hf.le _ h (Ideal.subset_span (Set.mem_range_self i))).2
  · intro h
    apply local_le x hf.ge
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨equation_zero x I f hx hf i, congrFun h i⟩

end SHIGURE.FirstOrder
