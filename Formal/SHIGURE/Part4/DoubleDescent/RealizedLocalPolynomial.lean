import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalUnits
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsData

/-! # Polynomial records for Definition 10.7 and Theorem 10.8

## Implementation notes

Different vertices may carry different equations. Imposing a single
family on the ambient category would require every vertex to satisfy
every Law. Instead, test each family on the original polynomial models
and on their cells, retaining the two reconstructions of Theorem 10.6.
The unit tests use the very same coefficient charts as the scalar Laws.
-/

noncomputable section
namespace SHIGURE.PolyGrid
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected PolySupport PolyBridge WholeContext.Presentation
  PrimitiveLocal EvaluatedDescent

universe u v w i t n
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U) {k : Type u} [CommRing k] (c : k →+* Γ(S, ⊤))
  {J : Type i} {I : J → Type w} (L : ∀ j, I j → Written k P)
  (joint : ∀ j, SupportCover.Together K (fun a => (L j a).refs))

/-- The polynomial realization of Theorem 10.3 with the joint support
condition of Setting 10.1 for each Law at each vertex. -/
def primitiveInput : RealizedLocal.Input J (Whole r b S U) (Double C r b K) where
  R := (coeffStage C r b K).restrict
  equiv := restrict_equiv C r b K
  UC := UC C r b K
  CU := CU C r b K
  P j := satisfies r b c (L j) U
  Q j := localLaws C r b K c (L j)
  detect j := laws_iff C r b K c (L j) (joint j)
  stable j {_ _} e := local_transport C r b K c (L j) e

/-- The exchange for `primitiveInput` is the marked polynomial comparison
of Theorem 10.6 with its original direction and local identifications. -/
theorem primitiveInput_xi :
    (primitiveInput C r b K c L joint).xi = xi C r b K := rfl

include joint in
/-- Definition 10.7 for supported polynomial Laws, prescribed unit sections
and the path and identification tests on an arbitrary record diagram. -/
theorem primitiveUnits [Category.{t} J] {Λ : J → Type n} (g : ∀ j, Λ j → Γ(S, ⊤))
    (H : Tests J) :
    Local (DiagramDescent.diagrams J (coeffStage C r b K).restrict)
      (accepts H fun j M => satisfies r b c (L j) U M ∧ ∀ a, IsUnit (g j a))
      (accepts H fun j M => localLaws C r b K c (L j) M ∧
        ∀ a i, IsUnit ((C.f i).appTop (g j a))) :=
  ((primitiveInput C r b K c L joint).units C.f (fun x => ⟨C.idx x, C.covers x⟩) g).records H

end SHIGURE.PolyGrid
