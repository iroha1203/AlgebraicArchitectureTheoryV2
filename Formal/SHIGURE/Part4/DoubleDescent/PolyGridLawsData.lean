import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsSupports
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridComparison
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsLift

/-! # Supported polynomial equations on the grid of Theorem 10.6

## Implementation notes

Each Law belongs to a closed support. Impose its equations at each
cell containing that support, using the given scalar map followed by
restriction of global sections. The primitive model and both of its
transition families are unchanged.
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

/-- Read every supported equation at each cell of Definition 10.4. -/
def localLaws : ObjectProperty (Double C r b K) :=
  fun X => ∀ i a, satisfies r b ((C.f a).appTop.hom.comp c) L (K.piece i) (X.obj.obj i a)

/-- An isomorphism of double data preserves all the supported polynomial equations. -/
theorem local_transport {X Y : Double C r b K} (e : X ≅ Y) (h : localLaws C r b K c L X) :
    localLaws C r b K c L Y := by
  intro i a
  let f := (grid C r b K).localFamily (horizontal C r b K) (vertical C r b K)
  exact satisfies_of_iso _ L (Pi.isoApp (Pi.isoApp (f.mapIso e) i) a) (h i a)

variable (joint : SupportCover.Together K (fun j => (L j).refs))

include joint in
/-- The joint support hypothesis of Setting 10.1 detects precisely the original
equations after the two actual restrictions of Theorem 10.6. -/
theorem laws_iff (A : Whole r b S U) :
    satisfies r b c L U A ↔ localLaws C r b K c L ((coeffStage C r b K).restrict.obj A) :=
  satisfies_iff_cells C c L K joint A

/-- Restriction to polynomial models satisfying the specified Laws. -/
def lawRestriction :
    (satisfies r b c L U).FullSubcategory ⥤ (localLaws C r b K c L).FullSubcategory :=
  TensorLaws.restrict (coeffStage C r b K).restrict _ _ (laws_iff C r b K c L joint)

end SHIGURE.PolyGrid
