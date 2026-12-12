import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeFrameAction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalColumns
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeBoundedPin

/-! # Actual GL action after a coefficient pullback

## Implementation notes

Read the state of a bounded comparison on the pulled model. The frame
itself need only exist over the test scheme, as in Theorem 8.6.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges PolynomialCandidateComparisonFrames LocallyFreePolynomialModels

variable {X Y : Scheme.{u}} {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds U.signature}
    (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X U n e)
    (a : Interpretation S U) (α : S ≅ U) (ha : Theory.ofInterpretation a = α.hom)
    (c : SheafPolynomialEndpointIso a A B) (q : Y ⟶ X) (s : S.signature.SortType)

/-- The native arrow of Theorem 8.6 acts on each pulled frame by
the very GL that realizes the local comparison in those frames. -/
theorem boundedFrameAction
    (p : Marked.freeModuleSheaf Y (m s) ≅ ((A.pullback q).str.carrier s))
    (t : Marked.freeModuleSheaf Y (m s) ≅ ((B.pullback q).str.carrier (a.onSort s)))
    (G : Matrix.GeneralLinearGroup (Fin (m s)) Γ(Y, ⊤))
    (h : (c.pullback q).onSort s = frameGL p t G) :
    map (Marked.freeModuleSheaf Y (m s))
        ((nativePolynomialPullback q).map (boundedModeEndpoint a α ha A B c).toHom) ⟨s, p.hom⟩ =
      frameAction ⟨a.onSort s, t.hom⟩ G := by
  let M := A.str.carrier s
  let F := (boundedModeEndpoint a α ha A B c).toHom
  have act := localColumns_map q p.hom F (⟨s, 𝟙 M⟩ : Points M (boundedModeObject A))
  have glob := map_boundedModeEndpoint A B a α ha c s (𝟙 M)
  have eqn : (Scheme.Modules.pullback q).map (c.onSort s).hom = (frameGL p t G).hom :=
    congrArg Iso.hom h
  have result := act.trans (congrArg (localColumns q p.hom) glob)
  simp only [localColumns, Category.id_comp, eqn,
    frameGL, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc] at result
  rw [(Scheme.Modules.pullback q).map_id M, Category.comp_id] at result
  exact result

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
