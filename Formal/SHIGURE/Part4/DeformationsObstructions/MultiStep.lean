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

/-- The directional coefficient of a constant polynomial. -/
theorem empty_d (u : ι → k) :
    (empty ι k).d u = 0 := rfl

/-- The bilinear coefficient of a constant polynomial. -/
theorem empty_b (u v : ι → k) :
    (empty ι k).b u v = 0 := rfl

/-- The trilinear coefficient of a constant polynomial. -/
theorem empty_c (u v w : ι → k) :
    (empty ι k).c u v w = 0 := rfl

/-- The directional coefficient of a sum. -/
theorem plus_d (u : ι → k) :
    (F.plus G).d u = F.d u + G.d u := rfl

/-- The bilinear coefficient of a sum. -/
theorem plus_b (u v : ι → k) :
    (F.plus G).b u v = F.b u v + G.b u v := rfl

/-- The trilinear coefficient of a sum. -/
theorem plus_c (u v w : ι → k) :
    (F.plus G).c u v w = F.c u v w + G.c u v w := rfl

/-- The directional coefficient of a product with a variable. -/
theorem nextTerm_d (i : ι) (u : ι → k) :
    (F.nextTerm a p i).d u = aeval a p * u i + F.d u * a i := rfl

/-- The bilinear coefficient of a product with a variable. -/
theorem nextTerm_b (i : ι) (u v : ι → k) :
    (F.nextTerm a p i).b u v = F.d u * v i + F.d v * u i + F.b u v * a i := rfl

/-- The trilinear coefficient of a product with a variable. -/
theorem nextTerm_c (i : ι) (u v w : ι → k) :
    (F.nextTerm a p i).c u v w = F.b u v * w i + F.b u w * v i + F.b v w * u i + F.c u v w * a i := rfl

end Terms

end SHIGURE.Mixed
