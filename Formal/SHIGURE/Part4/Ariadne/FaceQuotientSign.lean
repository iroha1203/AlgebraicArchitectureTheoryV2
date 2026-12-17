import Formal.SHIGURE.Part4.Ariadne.FaceQuotientComparison
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientDifferential

/-! # The signed class in Theorem 11.8 -/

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

variable (fin : K.IsFinite) (H : Frame K R) (e : L.P.Fixed H)

/-- Theorem 11.8. The demand descends to the negative of the
relative defect in the original face quotient. -/
theorem signed :
    comparison k L R lin fin ((available k L R lin Set.univ).mkQ (demand k L R lin e)) =
      (LinearMap.range (globalD1 k lin L.P)).mkQ (-L.P.defect H e) :=
  representative k L R lin fin _

/-- The coherent face datum of Lemma 11.3 puts the signed
representative in the kernel of the induced differential. -/
theorem signed_closed (a : H.Coherent) :
    induced k L R lin H
      (comparison k L R lin fin ((available k L R lin Set.univ).mkQ (demand k L R lin e))) = 0 := by
  rw [signed, induced_mk]
  have hz : globalD2 k lin L.P (L.P.defect H e) = 0 := L.P.defect_closed H e a
  exact (map_neg (globalD2 k lin L.P) (L.P.defect H e)).trans (neg_eq_zero.mpr hz)

end SHIGURE.Ariadne.FaceQuotient
