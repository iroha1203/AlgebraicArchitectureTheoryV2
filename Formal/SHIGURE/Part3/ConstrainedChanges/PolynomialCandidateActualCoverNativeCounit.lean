import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedDescent

/-! # The native whole generator square for a bounded model conjugation -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations
open SemanticChanges

variable {X : Scheme.{u}} {S T : PolynomialTheory.{u}}
    {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature} {e : SheafPolynomialDegreeBounds T.obj.signature}
    {M M' : SheafPolynomialModel X S.obj m d} {N N' : SheafPolynomialModel X T.obj n e}

/-- Lift a bounded whole model isomorphism into the native row, with
identity on its original theory. -/
noncomputable def boundedNativeCounit {Y : Scheme.{u}} {U : PolynomialTheory.{u}}
    {m₀ : U.obj.signature.SortType → ℕ} {d₀ : SheafPolynomialDegreeBounds U.obj.signature}
    {B B' : SheafPolynomialModel Y U.obj m₀ d₀} (c : B ≅ B') :
    (⟨U, LocallyFreePolynomialModels.ofBounded B⟩ : TotalCategory (sheafPolynomialDiagramSemantics Y)) ≅
      ⟨U, LocallyFreePolynomialModels.ofBounded B'⟩ :=
  (sheafPolynomialFixedInclusion Y U).mapIso
    ((LocallyFreePolynomialModels.boundedEmbedding (X := Y) (T := U.obj) m₀ d₀).mapIso c)

/-- The native whole square of the original arbitrary mixed H follows
from the literal conjugation of its carrier maps. -/
theorem boundedNativeCounit_square (i : Interpretation S.obj T.obj)
    (c : M ≅ M') (d' : N ≅ N') (H : SheafPolynomialChange i M' N') :
    nativeWholeRecoveryFormula
      (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i M N
        (SheafPolynomialChange.conjugateByModelIso c d' H))
      (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i M' N' H)
      (boundedNativeCounit (U := S) c) (boundedNativeCounit (U := T) d') := by
  let L := boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i M N
    (SheafPolynomialChange.conjugateByModelIso c d' H)
  let R := boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i M' N' H
  let cs := (LocallyFreePolynomialModels.boundedEmbedding (X := X) (T := S.obj) m d).mapIso c
  let ct := (LocallyFreePolynomialModels.boundedEmbedding (X := X) (T := T.obj) n e).mapIso d'
  have recover := nativeWholeObjectsRecoverySquare (Y := X) L
    (⟨S, LocallyFreePolynomialModels.ofBounded M'⟩ : TotalCategory (sheafPolynomialDiagramSemantics X))
    (⟨T, LocallyFreePolynomialModels.ofBounded N'⟩ : TotalCategory (sheafPolynomialDiagramSemantics X))
    rfl rfl
  refine recover R (boundedNativeCounit (U := S) c) (boundedNativeCounit (U := T) d')
    rfl cs ct rfl (by rfl) rfl (by rfl) ?_
  intro s
  apply heq_of_eq
  change (SheafPolynomialChange.conjugateByModelIso c d' H).onSort s =
    c.hom.onSort s ≫ H.onSort s ≫ d'.inv.onSort (i.onSort s)
  exact SheafPolynomialChange.conjugateByModelIso_onSort c d' H s

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
