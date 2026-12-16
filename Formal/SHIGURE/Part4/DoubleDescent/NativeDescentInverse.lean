import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentMaps
import Formal.SHIGURE.Part4.DoubleDescent.InclusionIso

/-!
# Descent of inverses for native models in Theorem 10.3

The comparison is fully faithful on all model maps. Thus the inverse
constructed on overlaps in the descent category lifts to the original
models, and its restrictions recover the prescribed local inverses.
-/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (cover : DeclarationCover U)
  {A B : Models U}

/-- In the native case of Theorem 10.3 the reducts along a declaration
cover jointly reflect invertibility of arbitrary structure maps. -/
theorem isIso_iff_isIso_restrict (f : A ⟶ B) :
    IsIso f ↔ ∀ i, IsIso ((DeclarationContext.res (cover.subset i)).map f) := by
  constructor
  · intro hf i
    exact (DeclarationContext.res (cover.subset i)).map_isIso f
  · intro h
    haveI : IsIso ((comparison cover).map f) :=
      (Data.isIso_iff_isIso_app ((comparison cover).map f)).mpr h
    exact (Functor.FullyFaithful.ofFullyFaithful (comparison cover)).isIso_of_isIso_map f

/-- For the locally invertible families of Theorem 10.3, the squares
of Definition 10.2 suffice to make the assembled map invertible. -/
theorem isIso_assemble (g : (comparison cover).obj A ⟶ (comparison cover).obj B)
    (h : ∀ i, IsIso (g.app i)) : IsIso (assemble cover g) := by
  apply (isIso_iff_isIso_restrict cover _).mpr
  intro i
  rw [assemble_piece]
  exact h i

/-- Theorem 10.3 recovers the inverse on every patch from local
invertibility alone, with the same identifications as the forward map. -/
theorem inv_assemble_piece (g : (comparison cover).obj A ⟶ (comparison cover).obj B)
    (h : ∀ i, IsIso (g.app i)) (i : cover.Index) :
    (DeclarationContext.res (cover.subset i)).map
        (@inv _ _ _ _ (assemble cover g) (isIso_assemble cover g h)) = inv (g.app i) := by
  haveI := isIso_assemble cover g h
  exact ((DeclarationContext.res (cover.subset i)).map_inv (assemble cover g)).trans
    (IsIso.inv_eq_inv.mpr (assemble_piece cover g i))

end SHIGURE.Inclusion.Native
