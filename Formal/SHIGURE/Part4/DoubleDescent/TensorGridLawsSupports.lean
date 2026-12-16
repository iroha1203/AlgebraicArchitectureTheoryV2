import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsEquations

/-! # Tensor equations and domain inclusions on every cell of Definition 10.4

## Implementation notes

The joint support of Setting 10.1 is needed to reflect a Law globally.
Use the actual restrictions with their retained domains, so that the
result applies to the objects of the double comparison without choosing
new representatives.
-/

noncomputable section
namespace SHIGURE.TensorSupport
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext DeclarationContext.Selected DeclFields TensorBridge DomainCover
universe u v w t a b d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {k : Type u} [CommRing k] {J : Type w} (C : FppfCover.{u,v} S)
  (c : S ⟶ Spec (CommRingCat.of k)) (L : J → Written k P) (K : DeclarationCover U)
attribute [local instance] TensorAxis.flat_member

/-- Transport all supported equations and inclusions along any tensor model isomorphism. -/
theorem satisfies_of_iso {A B : Whole S U} (e : A ≅ B) :
    satisfies c L U A → satisfies c L U B :=
  fun h j g => DomainLaws.laws_of_iso _ _ c ((restriction S g).mapIso e) (h j g)

/-- Theorem 10.6 uses these declaration tests on the retained domains of the given model. -/
theorem satisfies_iff_pieces (joint : SupportCover.Together K (fun j => (L j).refs))
    (A : Whole S U) :
    satisfies c L U A ↔
      ∀ i, satisfies c L (K.piece i) ((keep (K.subset i) S).obj A) := by
  refine (local_iff c L K joint A).trans (forall_congr' fun i => ?_)
  rw [satisfies_iff, decompose_keep]
  exact Iff.rfl

/-- Joint support and the coefficient cover detect the original tensor Laws in Theorem 10.6. -/
theorem satisfies_iff_cells (joint : SupportCover.Together K (fun j => (L j).refs))
    (A : Whole S U) :
    satisfies c L U A ↔
      ∀ i a, satisfies (C.f a ≫ c) L (K.piece i)
        ((pull (signature (K.piece i)) (C.f a)).obj ((keep (K.subset i) S).obj A)) :=
  (satisfies_iff_pieces c L K joint A).trans (forall_congr' fun i =>
    satisfies_iff_fppf C c L ((keep (K.subset i) S).obj A))

end SHIGURE.TensorSupport
