import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionGlobal
import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionJoint
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveSheaf

/-! # Exchange of the two sheaf restrictions in Theorem 10.6

## Implementation notes

Group the coefficient direction by declaration piece. The simultaneous
change on edges is the one used to test the coefficient equations.
Assembling the isomorphisms before passing to checked data lets us
compare the overlap transitions without any extra hypotheses.
-/

noncomputable section
namespace SHIGURE.SheafCover.Nerve
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected
universe u v
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)

/-- Both endpoint comparisons in the grid of all charts and all declaration pieces. -/
def jointChange : Transition.Change (source C (signature U)) (target C (signature U))
    (Functor.pi (pieceSource C K)) (Functor.pi (pieceTarget C K))
    (Functor.pi' fun i => onCharts C (SheafBridge.inclusion (K.subset i)))
    (Functor.pi' fun i => onPairs C (SheafBridge.inclusion (K.subset i))) :=
  ⟨NatIso.pi' fun i => (reduct C (SheafBridge.inclusion (K.subset i))).src,
    NatIso.pi' fun i => (reduct C (SheafBridge.inclusion (K.subset i))).tgt⟩

/-- Both ways of grouping the restrictions give the same transition functor. -/
theorem jointChange_apply : (jointChange C K).apply = jointReduct C K := rfl

/-- On the global structures the two comparisons commute, including on overlaps. -/
def jointExchange :
    (Functor.pi' fun i => restrictDeclarationsFunctor S (SheafBridge.inclusion (K.subset i))) ⋙
        overlapComparison C (fun i => signature (K.piece i)) ≅
      compare C (signature U) ⋙ (valid C (signature U)).ι ⋙ (jointChange C K).apply :=
  Functor.isoWhiskerRight
    (NatIso.pi'
      (F := Functor.pi' fun i : K.Index =>
        restrictDeclarationsFunctor S (SheafBridge.inclusion (K.subset i)) ⋙
          compare C (signature (K.piece i)) ⋙ (valid C (signature (K.piece i))).ι)
      (G := Functor.pi' fun i : K.Index =>
        compare C (signature U) ⋙ (valid C (signature U)).ι ⋙
          (reduct C (SheafBridge.inclusion (K.subset i))).apply)
      (fun i => compareReductIso C (SheafBridge.inclusion (K.subset i))))
    (Transition.Family.bundle (pieceSource C K) (pieceTarget C K))

/-- Every local identification in this comparison is the identity. -/
theorem jointExchange_hom (A : Fiber (signature U) S) (i : K.Index) (a : C.I₀) :
    ((jointExchange C K).hom.app A).app i a =
      𝟙 (restrictStructure (C.f a) (restrictDeclarations (SheafBridge.inclusion (K.subset i)) A)) :=
  rfl

end SHIGURE.SheafCover.Nerve
