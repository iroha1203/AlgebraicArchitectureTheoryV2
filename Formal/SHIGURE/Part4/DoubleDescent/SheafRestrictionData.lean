import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveData
import Formal.SHIGURE.Part4.DoubleDescent.TransitionChange
import Formal.SHIGURE.Part2.Recovery.DeclarationRestriction

/-! # Declaration restrictions of the relative sheaf transitions in Definition 10.4

## Implementation notes

Use the actual named reduct on every member and every pair. The two
endpoint identifications come from its exchange with restriction of
coefficients in Part II. No unit or cocycle equation is used here.
-/

noncomputable section
namespace SHIGURE.SheafCover.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Copying Opposite
universe u v
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S) {σ τ : Signature.{u}}
  (n : SignatureNames σ τ)

/-- Restrict the full structures on the coefficient charts. -/
def onCharts : Charts C τ ⥤ Charts C σ :=
  Functor.pi fun i => restrictDeclarationsFunctor (C.X i) n

/-- Use the same declaration restriction on the actual overlaps. -/
def onPairs : Overlaps C τ ⥤ Overlaps C σ :=
  Functor.pi fun a => restrictDeclarationsFunctor (CoverOverlap C a.1 a.2) n

/-- The two projections of Definition 10.4 retain their own exchange comparisons. -/
def reduct : Transition.Change (source C τ) (target C τ) (source C σ) (target C σ)
    (onCharts C n) (onPairs C n) :=
  ⟨NatIso.pi' fun a => Functor.isoWhiskerLeft (Pi.eval (fun i => Fiber τ (C.X i)) a.1)
      (restrictDeclarations_changeIso (pullback.fst (C.f a.1) (C.f a.2)) n),
    NatIso.pi' fun a => Functor.isoWhiskerLeft (Pi.eval (fun i => Fiber τ (C.X i)) a.2)
      (restrictDeclarations_changeIso (pullback.snd (C.f a.1) (C.f a.2)) n)⟩

/-- Keep the given local maps on all selected sorts. -/
theorem reduct_map {A B : Raw C τ} (f : A ⟶ B) (i : C.I₀) (s : σ.SortType) :
    (((reduct C n).apply.map f).app i).onSort s = (f.app i).onSort (n.onSort s) := rfl

/-- On the overlap the comparisons are identities on the underlying sections. -/
theorem reduct_transition (A : Raw C τ) :
    ((reduct C n).move A).iso.hom = (onPairs C n).map A.iso.hom := by
  change 𝟙 _ ≫ (onPairs C n).map A.iso.hom ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

end SHIGURE.SheafCover.Nerve
