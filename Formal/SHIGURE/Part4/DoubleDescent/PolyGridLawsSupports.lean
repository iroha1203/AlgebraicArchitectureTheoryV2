import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsEquations
import Formal.SHIGURE.Part4.DoubleDescent.PolySupportRestriction

/-! # Polynomial Laws on all cells of Definition 10.4

## Implementation notes

Read each Law on the closure of its references. The joint support
condition of Setting 10.1 is used to recover global satisfaction from
the declaration charts, before recovering equations from the individual
coefficient tests on those charts.
-/

noncomputable section
namespace SHIGURE.PolySupport
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext DeclarationContext.Selected DeclFields PolyBridge
universe u v w t a b' d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {r : P.signature.SortType → ℕ} {b : SheafPolynomialDegreeBounds P.signature}
  {k : Type u} [CommRing k] {J : Type w} (C : FppfCover.{u,v} S) (c : k →+* Γ(S, ⊤))

variable (L : J → Written k P) (K : DeclarationCover U)

/-- Every supported polynomial equation of Setting 10.1 is invariant under
an isomorphism of the original polynomial models on the given context. -/
theorem satisfies_of_iso {A B : Whole r b S U} (e : A ≅ B) :
    satisfies r b c L U A → satisfies r b c L U B :=
  fun h j g => holds_of_iso c (L j) ((restriction r b S g).mapIso e) (h j g)

/-- On declaration pieces of Theorem 10.6 keep the actual prescribed reduct. -/
theorem satisfies_iff_pieces (joint : SupportCover.Together K (fun j => (L j).refs))
    (A : Whole r b S U) :
    satisfies r b c L U A ↔
      ∀ i, satisfies r b c L (K.piece i) (reduct (K.subset i) A) := by
  refine (local_iff r b c L K joint A).trans (forall_congr' fun i => ?_)
  rw [satisfies_iff, decompose_reduct]
  exact Iff.rfl

/-- In Theorem 10.6 joint support and the coefficient cover detect the original
ordinary and scalar Laws on the actual polynomial models in all cells. -/
theorem satisfies_iff_cells (joint : SupportCover.Together K (fun j => (L j).refs))
    (A : Whole r b S U) :
    satisfies r b c L U A ↔
      ∀ i a, satisfies r b ((C.f a).appTop.hom.comp c) L (K.piece i)
        ((reduct (K.subset i) A).pullback (C.f a)) :=
  (satisfies_iff_pieces c L K joint A).trans (forall_congr' fun i =>
    satisfies_iff_fppf C c L (reduct (K.subset i) A))

end SHIGURE.PolySupport
