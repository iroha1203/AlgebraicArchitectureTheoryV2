import Formal.SHIGURE.Part4.DoubleDescent.DomainRestrictionJoint
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeExample

/-! # The tensor comparison on a noninvertible map in Definition 10.4 -/

noncomputable section
namespace SHIGURE.DomainCover.Nerve.Example
open AlgebraicGeometry CategoryTheory SchemeDescent TensorBridge TensorBridge.Example
  DeclarationContext.Selected
universe u v w t a b c d
variable (C : FppfCover.{0,v} (Spec (CommRingCat.of ℤ))) (K : DeclarationCover context)

/-- The original coefficient identifications pass both equations on each piece.
Even with all declaration tests satisfied, the collapse cannot be inverted. -/
theorem comparison_contrast :
    let F := compare (signature context) C
    (∀ i, coherent (signature (K.piece i)) C
      ((reduct C (K.subset i)).move (F.obj (model 0)).obj)) ∧
      ¬ IsIso (F.map collapse) := by
  intro F
  letI := compare_equiv (signature context) C
  exact ⟨(coherent_iff_pieces C K _).mp (F.obj (model 0)).property,
    fun _ => collapse_not_isIso (isIso_of_reflects_iso _ F)⟩

/-- The comparison between the two orders intertwines the collapse on
every cell, with the actual exchange at each of its endpoints. -/
theorem collapse_square_cell (i : K.Index) (a : C.I₀) :
    let F := keep (K.subset i) (Spec (CommRingCat.of ℤ)) ⋙
      compare (signature (K.piece i)) C ⋙ (coherent (signature (K.piece i)) C).ι
    let G := compare (signature context) C ⋙ (coherent (signature context) C).ι ⋙
      (reduct C (K.subset i)).apply
    (F.map collapse).app a ≫ ((jointExchange C K).hom.app
      (realize (TensorDecl.Example.data 0))).app i a =
    ((jointExchange C K).hom.app
      (realize (TensorDecl.Example.data (𝟙 TensorMono.Example.line)))).app i a ≫
      (G.map collapse).app a :=
  congrArg (fun m => m.app i a) ((jointExchange C K).hom.naturality collapse)

end SHIGURE.DomainCover.Nerve.Example
