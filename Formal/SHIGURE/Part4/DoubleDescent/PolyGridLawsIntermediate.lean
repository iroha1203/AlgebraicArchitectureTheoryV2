import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsData

/-! # Supported polynomial equations on the intermediate models of Theorem 10.6

## Implementation notes

Transport the equations back along the chosen marking of the first
reconstruction. Along the coefficient axis this gives all tests of the
pulled-back equation. Along the declaration axis it gives the tests on
the reduct of each patch, with precisely its own scalar interpretation.
-/

noncomputable section
namespace SHIGURE.PolyGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected PolySupport PolyBridge WholeContext.Presentation
open CoeffPairs.Nerve (DiagramRestriction)
universe u v w t a b' d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)
open Reconstruction
variable {k : Type u} [CommRing k] {J : Type w} (c : k →+* Γ(S, ⊤)) (L : J → Written k P)

variable (X : (localLaws C r b K c L).FullSubcategory)

/-- Each first reconstruction over a declaration piece in Theorem 10.6
satisfies all polynomial Laws supported on that piece. -/
theorem coeff_intermediate (Y : (coeffStage C r b K).test.FullSubcategory)
    (e : (coeffStage C r b K).refineCharts.obj Y ≅
      ((grid C r b K).first (horizontal C r b K) (vertical C r b K)).functor.obj X.obj)
    (i : K.Index) : satisfies r b c L (K.piece i) (Y.obj.obj i) := by
  let F := ((grid C r b K).first (horizontal C r b K) (vertical C r b K)).inverse
  let g := F.mapIso e ≪≫
    ((grid C r b K).first (horizontal C r b K) (vertical C r b K)).unitIso.symm.app X.obj
  exact (satisfies_iff_fppf C c L _).mpr (local_transport C r b K c L g.symm X.property i)

/-- Joint support ensures that every first reconstruction over a coefficient
chart satisfies the full family of equations, with the chart's scalars. -/
theorem decl_intermediate (joint : SupportCover.Together K (fun j => (L j).refs))
    (Y : (declStage C r b K).test.FullSubcategory)
    (e : (declStage C r b K).refineCharts.obj Y ≅
      ((grid C r b K).second (horizontal C r b K) (vertical C r b K)).functor.obj X.obj)
    (a : C.I₀) : satisfies r b ((C.f a).appTop.hom.comp c) L U (Y.obj.obj a) := by
  let F := ((grid C r b K).second (horizontal C r b K) (vertical C r b K)).inverse
  let g := F.mapIso e ≪≫
    ((grid C r b K).second (horizontal C r b K) (vertical C r b K)).unitIso.symm.app X.obj
  exact (satisfies_iff_pieces _ L K joint _).mpr
    (fun i => local_transport C r b K c L g.symm X.property i a)

end SHIGURE.PolyGrid
