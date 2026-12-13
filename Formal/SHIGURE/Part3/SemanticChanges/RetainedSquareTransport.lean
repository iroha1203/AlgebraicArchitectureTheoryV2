import Formal.SHIGURE.Part3.ConstrainedChanges.NativeJointTotalCoherence
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingIsoHomTransportCoherence

/-! # Reading the context square on a total category

## Implementation notes

Pass the given equality of functors through the fiber inclusion.
The unit of the theory action occurs in this inclusion, also when
the scalar unit itself is not an equality.
-/

universe j h v u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory CategoryTheory.Pseudofunctor Opposite NativeCopyingTotalCellReadout
open SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] {A B C D : TheorySemantics.{j,h,u,v} J}

/-- In Theorem 7.6 the displayed modification of the context
square from Setting 7.1 acts by equality on total objects whenever
it is induced by the original functor equalities on all rows. -/
theorem retainedSquare_transport (α : A ⟶ B) (β : B ⟶ D) (γ : A ⟶ C) (δ : C ⟶ D)
    (χ : α ≫ β ≅ γ ≫ δ)
    (row : ∀ i, (α ≫ β).app i = (γ ≫ δ).app i)
    (hχ : ∀ i, χ.hom.as.app i = eqToHom (row i)) :
    isoHomTransport (totalSquare α β γ δ χ) := by
  intro X
  let p := congrArg Cat.Hom.toFunctor (row ⟨op X.base⟩)
  refine ⟨congrArg (fun L : A.obj ⟨op X.base⟩ ⥤ D.obj ⟨op X.base⟩ =>
    (⟨X.base, L.obj X.fiber⟩ : TotalCategory D)) p, ?_⟩
  simp only [totalSquare, CoGrothendieck.mapCompIso, Iso.trans_hom, NatTrans.comp_app,
    Iso.symm_hom, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, eqToIso.hom,
    eqToIso.inv, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (CoGrothendieck.ι D X.base).map
    ((χ.hom.as.app ⟨op X.base⟩).toNatTrans.app X.fiber) = eqToHom _
  rw [hχ]
  simp only [Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app, eqToHom_map]

end SHIGURE.SemanticChanges
