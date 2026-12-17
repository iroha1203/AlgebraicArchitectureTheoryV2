import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalGenerators

/-! # Locally generated ideals of Section 12.7 -/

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

/-- Local membership defines an ideal on every object. -/
def localIdeal (X : Cᵒᵖ) : Ideal (O.obj X) where
  carrier := {x | A.locus x ∈ J X.unop}
  zero_mem' := by
    apply J.superset_covering _ (J.top_mem X.unop)
    intro Z f _
    rw [locus_iff,map_zero]
    exact Ideal.zero_mem _
  add_mem' := by
    intro x y hx hy
    apply J.superset_covering _ (J.intersection_covering hx hy)
    intro Z f h
    rw [locus_iff,map_add]
    exact Ideal.add_mem _ h.1 h.2
  smul_mem' := by
    intro a x hx
    apply J.superset_covering _ hx
    intro Z f h
    rw [locus_iff,smul_eq_mul,map_mul]
    exact Ideal.mul_mem_left _ _ h

/-- Stable restriction is the restriction in the sheafified subfunctor. -/
def close : Ideals O where
  atObj := A.localIdeal J
  stable f := fun {_} h => (A.sections.sheafify J).map f h

/-- Local membership is measured on a covering sieve. -/
theorem close_iff (x : O.obj X) : x ∈ (A.close J).atObj X ↔ A.locus x ∈ J X.unop :=
  Iff.rfl

/-- Local generation retains the original sections. -/
theorem le_close (X : Cᵒᵖ) : A.atObj X ≤ (A.close J).atObj X :=
  fun _ h => A.sections.le_sheafify J X h

end Ideals

end SHIGURE.Conormal
