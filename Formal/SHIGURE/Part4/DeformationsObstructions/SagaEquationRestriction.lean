import Formal.SHIGURE.Part4.DeformationsObstructions.SagaEquationData

/-! # The quotient ring presheaf of Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace Equations
variable (E : Equations.{u,v,w,t,r,s} C)

/-- The ideal is stable because each required generator restricts to a generator. -/
theorem ideal_le {A B : Cᵒᵖ} (f : A ⟶ B) :
    E.ideal A ≤ (E.ideal B).comap (E.O.map f).hom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨i,a⟩,rfl⟩
  change E.O.map f (E.ν A i a) ∈ E.ideal B
  rw [E.symbolic]
  exact Ideal.subset_span ⟨⟨_,_⟩,rfl⟩

/-- The generated quotient restriction. -/
def cut {A B : Cᵒᵖ} (f : A ⟶ B) : E.Ring A →+* E.Ring B :=
  Ideal.quotientMap (E.ideal B) (E.O.map f).hom (E.ideal_le f)

/-- Restriction is computed on any representative. -/
theorem cut_mk {A B : Cᵒᵖ} (f : A ⟶ B) (x : E.O.obj A) :
    E.cut f (Ideal.Quotient.mk (E.ideal A) x) =
      Ideal.Quotient.mk (E.ideal B) (E.O.map f x) := Ideal.quotientMap_mk

/-- Observation rings modulo the symbolic violation coordinates. -/
def quotient : Cᵒᵖ ⥤ CommRingCat.{w} where
  obj A := CommRingCat.of (E.Ring A)
  map f := CommRingCat.ofHom (E.cut f)
  map_id A := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    change E.cut (𝟙 A) (Ideal.Quotient.mk (E.ideal A) x) = Ideal.Quotient.mk _ x
    rw [cut_mk,E.O.map_id]
    rfl
  map_comp {A B D} f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    change E.cut (f ≫ g) (Ideal.Quotient.mk (E.ideal A) x) =
      E.cut g (E.cut f (Ideal.Quotient.mk (E.ideal A) x))
    rw [cut_mk,cut_mk,cut_mk,E.O.map_comp]
    rfl

/-- The additive presheaf underlying the quotient rings. -/
def coeff : Cᵒᵖ ⥤ Ab.{w} := E.quotient ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab

end Equations

end SHIGURE.Saga
