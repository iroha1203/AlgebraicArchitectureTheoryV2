import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveModules
import Formal.SHIGURE.Part2.Schemes.FiniteLocallyFreeSheaf

/-! # Detecting equality on bundles for Theorem 10.6

## Implementation notes

Use faithfulness of the comparison for quasi-coherent modules. In the
polynomial case the prescribed ranks supply finite local freeness.
The same test works for both kinds of coefficient cover without
choosing a frame on any chart.
-/

noncomputable section
namespace SHIGURE.PolySupport
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite
universe u v w t a b' c d
variable {S : Scheme.{u}} {ι : Type t} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ S)

/-- Equality of the maps on every chart suffices for equality on the original
bundle whenever the coefficient comparison of Theorem 10.3 is faithful. -/
theorem bundle_ext [(CoeffPairs.Nerve.compare quasiCoherentModulesPseudofunctor f).Faithful]
    {A B : S.Modules} (hA : IsFiniteLocallyFreeModule A) (hB : IsFiniteLocallyFreeModule B)
    {m n : A ⟶ B} (h : ∀ i, (Scheme.Modules.pullback (f i)).map m =
      (Scheme.Modules.pullback (f i)).map n) : m = n := by
  let Q := quasiCoherentModulesPseudofunctor.{u}
  let X : Q.obj (.mk (op S)) := ⟨A, hA.quasiCoherent⟩
  let Y : Q.obj (.mk (op S)) := ⟨B, hB.quasiCoherent⟩
  let a : X ⟶ Y := ObjectProperty.homMk m
  let b : X ⟶ Y := ObjectProperty.homMk n
  have e : a = b := by
    apply (CoeffPairs.Nerve.compare Q f).map_injective
    apply ObjectProperty.hom_ext
    apply Transition.hom_ext
    funext i
    apply ObjectProperty.hom_ext
    exact h i
  exact congrArg (fun k => k.hom) e

end SHIGURE.PolySupport
