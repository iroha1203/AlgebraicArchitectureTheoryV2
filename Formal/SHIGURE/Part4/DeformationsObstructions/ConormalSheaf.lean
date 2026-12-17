import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalClosure
import Mathlib.CategoryTheory.Sites.Sheaf

/-! # The smallest ideal sheaf containing given sections -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{t})
  {X Y : Cᵒᵖ}
variable {O} (J : GrothendieckTopology C)
namespace Ideals
variable (A : Ideals O)
variable (hO : Presheaf.IsSheaf J (O ⋙ forget CommRingCat))

/-- The locality condition of Section 12.7 on each covering sieve. -/
def Local : Prop :=
  ∀ {X : Cᵒᵖ} (x : O.obj X), A.locus x ∈ J X.unop → x ∈ A.atObj X

include hO in
/-- The ideal sections glue uniquely exactly when membership is local. -/
theorem sheaf_iff :
    Presheaf.IsSheaf J A.sections.toFunctor ↔ A.Local J := by
  rw [isSheaf_iff_isSheaf_of_type]
  exact (A.sections.isSheaf_iff ((isSheaf_iff_isSheaf_of_type _ _).mp hO)).trans
    ⟨fun h _ => h _,fun h _ => h⟩

include hO in
/-- Local generation gives a genuine subsheaf of the ambient ring. -/
theorem close_sheaf : Presheaf.IsSheaf J (A.close J).sections.toFunctor := by
  rw [isSheaf_iff_isSheaf_of_type]
  exact A.sections.sheafify_isSheaf ((isSheaf_iff_isSheaf_of_type _ _).mp hO)

include hO in
/-- An additional round of locality adds no new sections. -/
theorem close_local : (A.close J).Local J :=
  ((A.close J).sheaf_iff J hO).mp (A.close_sheaf J hO)

/-- The closure is contained in every local family containing the generators. -/
theorem least {B : Ideals O} (hb : B.Local J) (e : ∀ X, A.atObj X ≤ B.atObj X)
    (X : Cᵒᵖ) : (A.close J).atObj X ≤ B.atObj X := by
  intro x hx
  apply hb x
  exact J.superset_covering (fun _ _ h => e _ h) ((A.close_iff J x).mp hx)

end Ideals

end SHIGURE.Conormal
