import Formal.SHIGURE.Part4.DoubleDescent.InclusionNative

/-!
# Recovery of all native structure maps in Theorem 10.3

## Implementation notes

For the images of two global models, the transition isomorphisms
are induced by equality of successive reducts. Reverse the indices in
the overlap equation to recover precisely Chapter 3's strict square.
Only the arrows between such objects use strict matching here.
-/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (cover : DeclarationCover U)
  {A B : Models U}

/-- Between two global restrictions the descent square is exactly
the strict arrow condition of Chapter 3. -/
def matchingMap (f : (comparison cover).obj A ⟶ (comparison cover).obj B) :
    Match.Hom (cover.read A) (cover.read B) where
  pieceMap := f.app
  overlap_comm i j :=
    (f.comm j i (overlapRight cover.piece i j) (overlapLeft cover.piece i j)).symm

/-- The reconstructed structure map uses the selected carriers of Chapter 3. -/
def assemble (f : (comparison cover).obj A ⟶ (comparison cover).obj B) : A ⟶ B :=
  cover.assemble (matchingMap cover f)

/-- The original local maps, including their action on every shared
sort, are recovered as the components of the descended arrow. -/
theorem assemble_piece (f : (comparison cover).obj A ⟶ (comparison cover).obj B)
    (i : cover.Index) :
    (DeclarationContext.res (cover.subset i)).map (assemble cover f) = f.app i :=
  cover.assemble_restrict (matchingMap cover f) i

/-- Restriction and assembly agree on the nose on every descent morphism. -/
theorem comparison_assemble (f : (comparison cover).obj A ⟶ (comparison cover).obj B) :
    (comparison cover).map (assemble cover f) = f :=
  Data.ext (assemble_piece cover f)

/-- Every arrow in the target between global restrictions lifts. -/
instance comparisonFull : (comparison cover).Full where
  map_surjective f := ⟨assemble cover f, comparison_assemble cover f⟩

/-- Theorem 10.3 for the full hom sets of native models. -/
def homEquiv : (A ⟶ B) ≃ ((comparison cover).obj A ⟶ (comparison cover).obj B) where
  toFun := (comparison cover).map
  invFun := assemble cover
  left_inv _ := (comparison cover).map_injective (comparison_assemble cover _)
  right_inv := comparison_assemble cover

end SHIGURE.Inclusion.Native
