import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCoefficients
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLinear

/-! # Extraction of the actual coefficients in Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open MvPolynomial
variable {k : Type u} [CommRing k] {ι : Type v}
variable (a : ι → k) (p : MvPolynomial ι k)

/-- Evaluation with zero pair correction reads the bilinear term directly. -/
theorem read_pair (u v : ι → k) : aeval (pairAt a u v 0) p =
    pack₂ (aeval a p) ((terms a p).d u) ((terms a p).d v) ((terms a p).b u v) := by
  rw [(expands a p).two,Terms.pair_eq,(symmetric a p).first.zero,zero_add]

/-- With all corrections zero, the coefficient of ε₁ ε₂ ε₃ is the
symmetric trilinear form. This works also in characteristics two and three. -/
theorem read_triple (u v w : ι → k) : aeval (tripleAt a u v w 0 0 0 0) p =
    pack₃ (aeval a p) ((terms a p).d u) ((terms a p).d v) ((terms a p).d w)
      ((terms a p).b u v) ((terms a p).b u w) ((terms a p).b v w)
      ((terms a p).c u v w) := by
  rw [(expands a p).three]
  simp only [Terms.pair_eq,Terms.residual_eq,(symmetric a p).first.zero,
    ((symmetric a p).second_right _).zero,zero_add,add_zero]

/-- Uniqueness of the monomial construction, including the empty set of variables. -/
theorem terms_unique {F : Terms ι k} (h : F.Symmetric) (g : F.Expands a p) :
    F = terms a p := by
  have e (u v w : ι → k) := (g.three u v w 0 0 0 0).symm.trans (read_triple a p u v w)
  simp only [pack₃_eq,Terms.pair_eq,Terms.residual_eq,h.first.zero,
    (h.second_right _).zero,zero_add,add_zero,true_and] at e
  have d : F.d = (terms a p).d := funext fun u => (e u 0 0).1
  have b : F.b = (terms a p).b := funext fun u => funext fun v => (e u v 0).2.2.2.1
  have c : F.c = (terms a p).c :=
    funext fun u => funext fun v => funext fun w => (e u v w).2.2.2.2.2.2
  calc
    F = Terms.mk F.d F.b F.c := rfl
    _ = Terms.mk (terms a p).d (terms a p).b (terms a p).c := by rw [d,b,c]
    _ = terms a p := rfl

end SHIGURE.Mixed
