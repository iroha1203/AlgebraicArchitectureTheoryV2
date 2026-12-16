import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionTests
import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveComparison

/-! # Exchanging the two restrictions of a global sheaf in Theorem 10.6

## Implementation notes

The chart comparisons are identities, but the canonical transitions
use transport between two iterated restrictions. We compare their
actions on common lifts and use `ofTests` to recover the square on
the fiber product. This keeps both endpoint comparisons of `reduct`.
-/

noncomputable section
namespace SHIGURE.SheafCover.Nerve
open AlgebraicGeometry CategoryTheory Copying Opposite
universe u v
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S) {σ τ : Signature.{u}}
  (n : SignatureNames σ τ)

/-- Read the transported transition as coherent sheaf data for use with `ofTests`. -/
private def reducedComparison (A : Fiber τ S) : Data C σ :=
  ⟨charts ((reduct C n).move ((compare C τ).obj A).obj),
    reduct_valid C n _ ((compare C τ).obj A).property⟩

/-- On every common lift both transitions carry the same section of the global sheaf. -/
private def exchangeMap (A : Fiber τ S) :
    canonical C (restrictDeclarations n A) ⟶ reducedComparison C n A := by
  refine ofTests (fun i => (restrictDeclarations_changeIso (C.f i) n).hom.app A) ?_
  intro s i j T a b x
  have hx : ∃ y, (A.carrier (n.onSort s)).val.map a.toBase.hom.op y = x :=
    ((A.carrier (n.onSort s)).val.mapIso a.toBase.op).toEquiv.surjective x
  obtain ⟨y, rfl⟩ := hx
  exact (compare_apply C τ A (n.onSort s) a b y).trans
    (compare_apply C σ (restrictDeclarations n A) s a b y).symm

/-- The comparison of the two restriction orders preserves the actual overlap maps. -/
private def exchangeApp (A : Fiber τ S) :
    ((compare C σ).obj (restrictDeclarations n A)).obj ≅
      (reduct C n).move ((compare C τ).obj A).obj := by
  refine Transition.isoMk (Iso.refl _) ?_
  funext a
  exact (exchangeMap C n A).comm a.1 a.2

/-- Declaration restriction commutes with the coefficient comparison on all
primitive-preserving morphisms, including noninvertible ones. -/
def compareReductIso :
    restrictDeclarationsFunctor S n ⋙ compare C σ ⋙ (valid C σ).ι ≅
      compare C τ ⋙ (valid C τ).ι ⋙ (reduct C n).apply :=
  NatIso.ofComponents (exchangeApp C n) (by
    intro A B f
    apply Transition.hom_ext
    funext i
    exact (restrictDeclarations_changeIso (C.f i) n).hom.naturality f)

/-- The comparison retains the original identification on each chart. -/
theorem compareReductIso_hom_app (A : Fiber τ S) (i : C.I₀) :
    ((compareReductIso C n).hom.app A).app i =
      𝟙 (restrictStructure (C.f i) (restrictDeclarations n A)) := rfl

/-- The inverse comparison also fixes each chart. -/
theorem compareReductIso_inv_app (A : Fiber τ S) (i : C.I₀) :
    ((compareReductIso C n).inv.app A).app i =
      𝟙 (restrictDeclarations n (restrictStructure (C.f i) A)) := rfl

end SHIGURE.SheafCover.Nerve
