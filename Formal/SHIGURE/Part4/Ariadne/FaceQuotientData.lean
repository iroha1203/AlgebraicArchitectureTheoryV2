import Formal.SHIGURE.Part4.Ariadne.DemandCriterion
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The two quotients at full permission in Theorem 11.8

## Implementation notes

Keep the relative cochains in degree two, prior to imposing the
degree-three equation. The first quotient uses the full differential,
the other first eliminates always allowed edges and then candidates.
-/

noncomputable section
namespace SHIGURE.Ariadne.FaceQuotient
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space Demand
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

/-- Theorem 11.8. Relative face space modulo all edge changes. -/
abbrev Faces := (G2 k L.P R) ⧸ LinearMap.range (globalD1 k lin L.P)

/-- Eliminate all candidates in the original obstruction space. -/
abbrev Twice := O k L R lin ⧸ available k L R lin Set.univ

/-- Theorem 11.8. At full permission every global relative cochain
is admitted, so the original image is the entire differential image. -/
theorem full_image :
    image k L R lin Set.univ = LinearMap.range (globalD1 k lin L.P) := by
  ext v
  constructor
  · rintro ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, fun d h => (h (Set.mem_univ d)).elim, rfl⟩

/-- The always allowed differential is a restriction of the global one. -/
theorem contained :
    LinearMap.range (D k L R lin) ≤ LinearMap.range (globalD1 k lin L.P) :=
  (always_le k L R lin Set.univ).trans_eq (full_image k L R lin)

end SHIGURE.Ariadne.FaceQuotient
