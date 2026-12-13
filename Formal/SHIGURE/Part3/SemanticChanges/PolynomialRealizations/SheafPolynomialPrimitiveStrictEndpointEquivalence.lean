import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPrimitiveEndpointFiber
import Mathlib.CategoryTheory.Groupoid.Discrete

/-! # The strict two-endpoint primitive fiber is the discrete whole native Hom set -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels.PrimitiveSheafChange

open AlgebraicGeometry CategoryTheory

variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {i : Interpretation S T}
  {A : LocallyFreePolynomialModels X S} {B : LocallyFreePolynomialModels X T}

/-- In the strict fiber of Theorem 7.6, lifting the identity forces both endpoint components up to
the specified object equalities. -/
private theorem strictEndpointComparison_maps {M N : StrictEndpointFiber i A B} (f : M ⟶ N) :
    (endpoints X i).map f.1 = eqToHom M.2 ≫ 𝟙 (Core.mk A, Core.mk B) ≫ eqToHom N.2.symm := by
  letI : Functor.IsHomLift (endpoints X i) (𝟙 (Core.mk A, Core.mk B)) f.1 := f.2
  exact IsHomLift.fac' (endpoints X i) (𝟙 (Core.mk A, Core.mk B)) f.1

/-- All strict fiber comparisons are determined by their forced endpoint identifications. -/
theorem strictEndpointComparison_unique {M N : StrictEndpointFiber i A B} (f g : M ⟶ N) : f = g := by
  have mapped := (strictEndpointComparison_maps f).trans (strictEndpointComparison_maps g).symm
  apply Functor.Fiber.hom_ext
  apply Comparison.ext <;> apply Iso.ext
  · exact congrArg (fun h => h.1.iso.hom) mapped
  · exact congrArg (fun h => h.2.iso.hom) mapped

/-- Every actual strict fiber comparison fixes the corresponding whole model Hom. -/
theorem strictEndpointHom_invariant {M N : StrictEndpointFiber i A B} (f : M ⟶ N) :
    strictEndpointHom M = strictEndpointHom N := by
  rcases M with ⟨⟨A₀, B₀, h⟩, fixedM⟩
  rcases N with ⟨⟨A₁, B₁, k⟩, fixedN⟩
  have a₀ : A₀ = A := congrArg (fun p => p.1.of) fixedM
  have b₀ : B₀ = B := congrArg (fun p => p.2.of) fixedM
  have a₁ : A₁ = A := congrArg (fun p => p.1.of) fixedN
  have b₁ : B₁ = B := congrArg (fun p => p.2.of) fixedN
  subst A₀
  subst B₀
  subst A₁
  subst B₁
  have base := strictEndpointComparison_maps f
  simp only [eqToHom_refl, Category.comp_id] at base
  have left : f.1.sourceIso.hom = 𝟙 A := congrArg (fun g => g.1.iso.hom) base
  have right : f.1.targetIso.hom = 𝟙 B := congrArg (fun g => g.2.iso.hom) base
  have square := (Comparison.comm_iff _ _).1 f.1.comm
  change f.1.sourceIso.hom ≫ k.toHom = h.toHom ≫ (interpretationPullbackFunctor i).map f.1.targetIso.hom at square
  rw [left, right, Category.id_comp] at square
  rw [strictEndpointHom_ofState h, strictEndpointHom_ofState k]
  have compIdentity := (congrArg (fun m => h.toHom ≫ m)
    ((interpretationPullbackFunctor (X := X) i).map_id B)).trans (Category.comp_id h.toHom)
  exact (square.trans compIdentity).symm

/-- The literal strict fiber reads the entire supplied native model Hom. -/
def strictEndpointReadout (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X S) (B : LocallyFreePolynomialModels X T) :
    StrictEndpointFiber i A B ⥤ Discrete (A ⟶ (interpretationPullbackFunctor i).obj B) where
  obj M := Discrete.mk (strictEndpointHom M)
  map f := Discrete.eqToHom (strictEndpointHom_invariant f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The strict two-endpoint fiber is equivalent to the discrete category of all original Homs. -/
def strictEndpointEquivalence (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X S) (B : LocallyFreePolynomialModels X T) :
    StrictEndpointFiber i A B ≌ Discrete (A ⟶ (interpretationPullbackFunctor i).obj B) where
  functor := strictEndpointReadout i A B
  inverse := Discrete.functor strictEndpointObject
  unitIso := NatIso.ofComponents (fun M => eqToIso (strictEndpointObject_strictEndpointHom M).symm)
    (fun _ => strictEndpointComparison_unique _ _)
  counitIso := Discrete.natIso (fun h => Discrete.eqToIso (strictEndpointHom_strictEndpointObject h.as))
  functor_unitIso_comp _ := Subsingleton.elim _ _

end SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels.PrimitiveSheafChange
