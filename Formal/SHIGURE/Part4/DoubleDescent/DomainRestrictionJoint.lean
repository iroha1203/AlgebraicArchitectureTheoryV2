import Formal.SHIGURE.Part4.DoubleDescent.DomainRestrictionGlobal
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveComparison

/-! # Joint exchange of tensor restrictions in Theorem 10.6

## Implementation notes

The signatures and domain submodules vary with the declaration piece.
Use a dependent product of the coefficient transitions to retain both
flat projections on each overlap. Bundling the comparison isomorphisms
then preserves their mixed squares and the specified map on each cell.
-/

noncomputable section
namespace SHIGURE.DomainCover.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorBridge TensorAxis
universe u v w t a b c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)
attribute [local instance] flat_member

/-- Restrict both ends of a coefficient transition to every declaration piece. -/
def jointChange : Transition.Change (source (signature U) C) (target (signature U) C)
    (Functor.pi fun i : K.Index => source (signature (K.piece i)) C)
    (Functor.pi fun i : K.Index => target (signature (K.piece i)) C)
    (Functor.pi' fun i : K.Index => onCharts C (K.subset i))
    (Functor.pi' fun i : K.Index => onPairs C (K.subset i)) :=
  ⟨NatIso.pi' fun i => (reduct C (K.subset i)).src,
    NatIso.pi' fun i => (reduct C (K.subset i)).tgt⟩

/-- Comparing on each declaration piece agrees with restricting the global
coefficient comparison, including the transitions on the overlaps. -/
def jointExchange :
    (Functor.pi' fun i : K.Index => keep (K.subset i) S) ⋙
      Transition.Family.overlap
        (fun i : K.Index => source (signature (K.piece i)) C)
        (fun i : K.Index => target (signature (K.piece i)) C)
        (fun i => compare (signature (K.piece i)) C ⋙ (coherent (signature (K.piece i)) C).ι) ≅
    compare (signature U) C ⋙ (coherent (signature U) C).ι ⋙ (jointChange C K).apply :=
  Functor.isoWhiskerRight
    (NatIso.pi'
      (F := Functor.pi' fun i : K.Index => keep (K.subset i) S ⋙
        compare (signature (K.piece i)) C ⋙ (coherent (signature (K.piece i)) C).ι)
      (G := Functor.pi' fun i : K.Index => compare (signature U) C ⋙
        (coherent (signature U) C).ι ⋙ (reduct C (K.subset i)).apply)
      (fun i => compareReductIso C (K.subset i)))
    (Transition.Family.bundle
      (fun i : K.Index => source (signature (K.piece i)) C)
      (fun i : K.Index => target (signature (K.piece i)) C))

/-- The identification on each cell is the flat exchange for its partial model. -/
theorem jointExchange_hom (A : Whole S U) (i : K.Index) (a : C.I₀) :
    ((jointExchange C K).hom.app A).app i a =
      (TensorAxis.exchange (C.f a) (K.subset i)).hom.app A := rfl

end SHIGURE.DomainCover.Nerve
