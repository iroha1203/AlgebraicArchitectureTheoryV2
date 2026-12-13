import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentNamedFixedDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedComparisonDescent

/-! # The original named fixed marks on the actual C2 glued models -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

/-- The actual local fixed family on the original models uses the same
transition square in the canonical C2 presentation. -/
theorem fixedReduct_compatible_on_comparison {X : Scheme.{u}} {S : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    {m : S.signature.SortType → ℕ} {dS : SheafPolynomialDegreeBounds S.signature}
    {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (Eqn : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
    (cover : FppfCover.{u,v} X) (F : SheafPolynomialModel X S m dS)
    (M : SheafPolynomialModel X (equationTheory Eqn) rank d) (a : Interpretation S (equationTheory Eqn))
    (C : ∀ r : cover.I₀, SheafPolynomialEndpointIso a (F.pullback (cover.f r)) (M.pullback (cover.f r)))
    (native : EndpointNativeCoverCompatible cover C) :
    PolynomialFixedReductCompatible Eqn rank d cover
      ((fppfPolynomialComparison (equationTheory Eqn) rank d cover).obj M) F a C := by
  let D := (fppfPolynomialComparison (equationTheory Eqn) rank d cover).obj M
  apply (polynomialFixedReductCompatible_iff_original Eqn rank d cover D F a C).2
  intro s Y q r l p b hp hb
  have component := polynomialComparison_hom_onSort (equationTheory Eqn) rank d cover M q p b hp hb (a.onSort s)
  exact (congrArg (fun h => (Scheme.Modules.pullback p).map ((C r).onSort s).hom ≫ h) component).trans
    (native.onSort s q p b hp hb)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (f : P.FixedBlock)

/-- Read the interpretation from each fixed declaration of Definition 8.5 to test compatibility on
the same glued vertex. -/
private abbrev inclusion (f : P.FixedBlock) :=
  (P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f))

/-- The actual reconstructed named chart marks are compatible with the
same C2 vertex datum used in the local-to-global original diagram. -/
theorem affineNamedFixedC2_compatible :
    PolynomialFixedReductCompatible (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
      (P.degree (P.fixedVertex f)).toSheaf A.affineFppfCover (A.affineVertexDatum (P.fixedVertex f))
      (originalFixedSource P T f) (inclusion f) (A.affineNamedFixedLocal f) :=
  fixedReduct_compatible_on_comparison (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
    (P.degree (P.fixedVertex f)).toSheaf A.affineFppfCover (originalFixedSource P T f)
    (A.model (P.fixedVertex f)) (inclusion f) (A.affineNamedFixedLocal f) (A.affineNamedFixedDatum f).property

/-- A unique original fixed mark on the effective C2 vertex realizes both
arrows of the prescribed fixed reduct on the actual cover. The compatibility
has been derived from the same reconstructed named charts. -/
theorem affineNamedFixedC2_existsUnique :
    ∃! c : SheafPolynomialEndpointIso (inclusion f) (originalFixedSource P T f) (A.affineC2Model (P.fixedVertex f)),
      ∀ (r : A.affineFppfCover.I₀) (s : (P.fixedSignature f).SortType),
        (Scheme.Modules.pullback (A.affineFppfCover.f r)).mapIso (c.onSort s) =
          (polynomialMixedNormalizedFixedReduct (P.equation (P.fixedVertex f))
            (P.rank (P.fixedVertex f)) (P.degree (P.fixedVertex f)).toSheaf
            A.affineFppfCover (A.affineVertexDatum (P.fixedVertex f)) (originalFixedSource P T f)
            (inclusion f) (A.affineNamedFixedLocal f) r).onSort s :=
  polynomialMixedFixedReduct_existsUnique (P.equation (P.fixedVertex f))
    (P.rank (P.fixedVertex f)) (P.degree (P.fixedVertex f)).toSheaf
    A.affineFppfCover (A.affineVertexDatum (P.fixedVertex f)) (originalFixedSource P T f)
    (inclusion f) (A.affineNamedFixedLocal f) (A.affineNamedFixedC2_compatible f)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
