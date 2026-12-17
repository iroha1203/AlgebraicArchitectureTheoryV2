import Formal.SHIGURE.Part4.Ariadne.FiberConeComplex
import Formal.SHIGURE.Part4.Ariadne.FiberConeProjection

/-! # The distinguished class of Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

namespace Cone
variable (F : C ⟶ D) (h : C.d 2 3 δ = 0) (k : Object D (F.f 2 δ))

/-- The target equation and the cocycle equation together make
the pair a degree-one cocycle. -/
def marked : Cocycles (complex F) 1 :=
  ⟨(k.value, δ), by
    change (complex F).d 1 (1+1) (k.value, δ) = 0
    rw [complex_d]
    exact Prod.ext (by exact (congrArg (· + F.f 2 δ) k.law).trans (neg_add_cancel _))
      (by exact (congrArg Neg.neg h).trans neg_zero)⟩

/-- The cohomology class of the specified pair, using the full cone. -/
def obstruction : (complex F).homology 1 :=
  project (complex F) 1 (marked F h k)

/-- A preimage of the pair is precisely a correction and a label
from its image to the specified target. -/
theorem preimage (b : D.X 0) (a : C.X 1) :
    (complex F).d 0 1 (b,a) = (k.value,δ) ↔
      C.d 1 2 a = -δ ∧ k.value = F.f 1 a + D.d 0 1 b := by
  rw [show (complex F).d 0 1 = diff F 0 from complex_d F 0]
  change (D.d 0 1 b + F.f 1 a, -C.d 1 2 a) = (k.value,δ) ↔ _
  rw [Prod.mk.injEq, add_comm, neg_eq_iff_eq_neg, and_comm]
  exact and_congr_right' eq_comm

include h in
/-- Vanishing in native cohomology is equivalent to the two concrete equations. -/
theorem obstruction_zero :
    obstruction F h k = 0 ↔ ∃ (a : C.X 1) (b : D.X 0),
      C.d 1 2 a = -δ ∧ k.value = F.f 1 a + D.d 0 1 b := by
  rw [obstruction, project_zero (complex F) 1 0 rfl]
  constructor
  · rintro ⟨⟨b,a⟩, e⟩
    exact ⟨a,b,(preimage F k b a).mp e⟩
  · rintro ⟨a,b,ha,hb⟩
    exact ⟨(b,a),(preimage F k b a).mpr ⟨ha,hb⟩⟩

end Cone

end SHIGURE.Ariadne.Recovery
