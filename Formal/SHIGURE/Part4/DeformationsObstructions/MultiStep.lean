import Formal.SHIGURE.Part4.DeformationsObstructions.MultiEval

/-! # The monomial induction of Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open MvPolynomial
variable {k : Type u} [CommRing k] {ι : Type v}
variable (a : ι → k) (p : MvPolynomial ι k)
namespace Terms
variable (F G : Terms ι k)

/-- Positive degrees of a constant polynomial. -/
def empty (ι : Type v) (k : Type u) [CommRing k] : Terms ι k :=
  ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩

/-- Combine two expansions by coefficientwise addition. -/
def plus : Terms ι k :=
  ⟨fun u => F.d u + G.d u, fun u v => F.b u v + G.b u v,
    fun u v w => F.c u v w + G.c u v w⟩

/-- Multiply the polynomial by one more coordinate. Each parameter can
come from that coordinate in at most one position. -/
def nextTerm (i : ι) : Terms ι k where
  d u := aeval a p * u i + F.d u * a i
  b u v := F.d u * v i + F.d v * u i + F.b u v * a i
  c u v w := F.b u v * w i + F.b u w * v i + F.b v w * u i + F.c u v w * a i

end Terms

end SHIGURE.Mixed
