import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticModelIso
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingPoints

/-! # Closure of the arithmetic locus under the full right basis action -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  {J₀ J₁ : Type u} (L₀ : J₀ → ArithmeticEquation R sig₀) (L₁ : J₁ → ArithmeticEquation R sig₁)
  {S : Type u} [CommRing S] [Algebra R S]

/-- Native comparisons preserve and reflect both endpoint conditions of Proposition 7.9. -/
theorem NaturalLinearComparison.satisfiesLaws_iff
    {p q : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D} (a : NaturalLinearComparison p q) :
    p.SatisfiesLaws E₀ E₁ d₀ d₁ D L₀ L₁ ↔ q.SatisfiesLaws E₀ E₁ d₀ d₁ D L₀ L₁ :=
  and_congr (forall_congr' fun j => a.sourceIso.satisfiesLaw_iff (algebraMap R S) (L₀ j).2.2)
    (forall_congr' fun j => a.targetIso.satisfiesLaw_iff (algebraMap R S) (L₁ j).2.2)

namespace ArithmeticMovingPoint

variable (p : ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁ S)

/-- Apply any allowed pair of bases, retaining all Chapter 6 Laws. -/
def changeBasis (g : MovingBasisGroup (D.baseChange (algebraMap R S))) :
    ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁ S :=
  ⟨p.val.changeBasis g,
    ((NaturalLinearComparison.ofBasis p.val g).satisfiesLaws_iff
      E₀ E₁ d₀ d₁ D L₀ L₁).mp p.property⟩

/-- Forgetting the arithmetic proofs gives the original change of bases. -/
theorem changeBasis_val (g : MovingBasisGroup (D.baseChange (algebraMap R S))) :
    (p.changeBasis E₀ E₁ d₀ d₁ D L₀ L₁ g).val = p.val.changeBasis g := rfl

/-- The original right unit law descends to the arithmetic locus. -/
theorem changeBasis_one : p.changeBasis E₀ E₁ d₀ d₁ D L₀ L₁ 1 = p :=
  Subtype.ext p.val.changeBasis_one

/-- Composition uses the right action order for both families of bases. -/
theorem changeBasis_mul (g h : MovingBasisGroup (D.baseChange (algebraMap R S))) :
    (p.changeBasis E₀ E₁ d₀ d₁ D L₀ L₁ g).changeBasis E₀ E₁ d₀ d₁ D L₀ L₁ h =
      p.changeBasis E₀ E₁ d₀ d₁ D L₀ L₁ (g * h) :=
  Subtype.ext (p.val.changeBasis_mul g h)

/-- The state matrix transforms by the original formula, even when singular. -/
theorem changeBasis_matrix (g : MovingBasisGroup (D.baseChange (algebraMap R S)))
    (s : sig₀.SortType) :
    (p.changeBasis E₀ E₁ d₀ d₁ D L₀ L₁ g).val.change.val.val.matrices s =
      (show Matrix (Fin (n (i.onSort s))) (Fin (n (i.onSort s))) S from ↑((g.val.2 (i.onSort s))⁻¹)) *
        p.val.change.val.val.matrices s *
          (show Matrix (Fin (m s)) (Fin (m s)) S from g.val.1 s) :=
  p.val.changeBasis_matrix g s

end ArithmeticMovingPoint
end SHIGURE.PolynomialRealizations
