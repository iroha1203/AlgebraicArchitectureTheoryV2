import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearBlock

/-! # The common obstruction space after subdivision in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable (L : Layout K) (h : e ∈ L.always)

/-- The face identification descends to the cokernel of the
always allowed block, with no choice of lifts of quotient classes. -/
def quotientLine : Demand.O k L R lin ≃ₗ[k] Demand.O k (layout e L) F.selection (F.linear k lin) :=
  Submodule.Quotient.equiv _ _ (F.faceLine k L) (F.block_range k lin L h).symm

/-- Every relative face representative gives the corresponding class. -/
theorem quotient_project (a : Space.G2 k L.P R) :
    F.quotientLine k lin L h (Demand.project k L R lin a) =
      Demand.project k (layout e L) F.selection (F.linear k lin) (F.faceLine k L a) := rfl

/-- The signed right hand side of the repair equation is preserved
without requiring the three-cell condition. -/
theorem quotient_demand {H : Frame K R} (hf : L.P.Fixed H) :
    F.quotientLine k lin L h (Demand.demand k L R lin hf) =
      Demand.demand k (layout e L) F.selection (F.linear k lin) ((F.fixed_iff H L.P).mpr hf) := by
  have hd : F.faceLine k L (L.P.defect H hf) =
      (layout e L).P.defect (F.frame H) ((F.fixed_iff H L.P).mpr hf) :=
    F.relative_defect L H hf
  rw [Demand.demand, F.quotient_project, map_neg, hd]
  rfl

end Factor

end SHIGURE.Ariadne.Subdivision
