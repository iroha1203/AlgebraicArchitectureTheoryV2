import Formal.SHIGURE.Part4.Ariadne.FaceQuotientAdditive
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientSign
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientLinear

/-! # The two signs of the same relative defect in Theorems 11.5 and 11.8 -/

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

variable (fin : K.IsFinite) (H : Frame K R) (e : L.P.Fixed H) (a : H.Coherent)

/-- The two comparisons send the same closed representative to
the same element of the kernel. -/
theorem agree (z : L.Z2 R) :
    additiveEquiv k L R lin H (L.class2 Set.univ H z) =
      linearEquiv k L R lin H (Submodule.mkQ (R := k) (M := LinearMap.ker (globalD2 k lin L.P))
        (LinearMap.range (intoCycles k L R lin H)) z) := by
  rw [linearEquiv_mk]
  rfl

/-- Theorem 11.8. The image of the demand in the kernel is the
negative of the obstruction in (11.5), which uses the positive defect. -/
theorem obstruction :
    additiveEquiv k L R lin H (-L.obstruction Set.univ H e a) =
      ⟨comparison k L R lin fin ((available k L R lin Set.univ).mkQ (demand k L R lin e)),
        signed_closed k L R lin fin H e a⟩ := by
  rw [map_neg]
  apply Subtype.ext
  exact (map_neg (LinearMap.range (globalD1 k lin L.P)).mkQ (L.P.defect H e)).symm

end SHIGURE.Ariadne.FaceQuotient
