import Formal.SHIGURE.Part4.Ariadne.FaceQuotientTest
import Formal.SHIGURE.Part4.Ariadne.TransversalFrozen

/-! # Full permission with and without a surviving obstruction in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open Space CellExample
universe u
variable (k : Type u) [Field k] (g : Multiplicative k)

/-- For the same nonidentity comparison, the signed class vanishes
with one candidate but survives with both loops fixed. -/
theorem face_pair (hg : g ≠ 1) :
    (LinearMap.range (globalD1 k (scalar_linear k) layout.P)).mkQ
        (-layout.P.defect (frame g) (fixed_loop g)) = 0 ∧
    (LinearMap.range (globalD1 k (scalar_linear k) frozen.P)).mkQ
        (-frozen.P.defect (frame g) (fun _ h => False.elim h)) ≠ 0 :=
  ⟨(FaceQuotient.zero_iff k layout (selection (Multiplicative k)) (scalar_linear k)
      (frame g) (fixed_loop g)).mpr ⟨repair g⟩,
    mt (FaceQuotient.zero_iff k frozen (selection (Multiplicative k)) (scalar_linear k)
      (frame g) (fun _ h => False.elim h)).mp (frozen_impossible k g hg)⟩

end SHIGURE.Ariadne.ReferenceExample
