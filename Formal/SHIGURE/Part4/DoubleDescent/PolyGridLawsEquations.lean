import Formal.SHIGURE.Part4.DoubleDescent.PolySupportComparison
import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeRestriction

/-! # Detecting supported polynomial equations on coefficient charts in Theorem 10.6

## Implementation notes

Compare the test structure after pullback with the original composite
test. For arithmetic, change the scalar interpretation by the map on
global sections as in Proposition 7.9. Descent of each equality uses
quasi-coherence of its output bundle.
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

/-- For a Law on its support in Setting 10.1, the two kinds of equations
can be checked on the original coefficient charts with all their tests. -/
theorem holds_iff_fppf (L : Written k P) (A : Whole r b S (closure L.refs)) :
    Holds c L A ↔ ∀ i, Holds ((C.f i).appTop.hom.comp c) L (A.pullback (C.f i)) := by
  have qc := fun s => (A.carrierRank s).1.quasiCoherent
  constructor
  · intro h i
    constructor
    · intro T g j
      exact Structure.law_holds_of_iso (A.str.pullbackTestStructureIso (C.f i) T g).symm
        (h.1 T (g ≫ C.f i) j)
    · intro j
      exact (A.str.satisfiesLaw_iff_cover c C (L.scalar j).2.2 (qc _)).mp (h.2 j) i
  · intro h
    constructor
    · intro T g j
      apply (A.str.equation_holds_iff_fppf qc C (L.equations j)).mpr _ T g
      intro i Y p
      exact Structure.law_holds_of_iso (A.str.pullbackTestStructureIso (C.f i) Y p)
        ((h i).1 Y p j)
    · intro j
      exact (A.str.satisfiesLaw_iff_cover c C (L.scalar j).2.2 (qc _)).mpr
        (fun i => (h i).2 j)

/-- All supported equations of Theorem 10.6 on an arbitrary declaration context
are detected after coefficient change. -/
theorem satisfies_iff_fppf (L : J → Written k P) (A : Whole r b S U) :
    satisfies r b c L U A ↔ ∀ i,
      satisfies r b ((C.f i).appTop.hom.comp c) L U (A.pullback (C.f i)) := by
  constructor
  · intro h i j a
    rw [← reduct_pull]
    exact (holds_iff_fppf C c (L j) _).mp (h j a) i
  · intro h j a
    apply (holds_iff_fppf C c (L j) _).mpr
    intro i
    rw [reduct_pull]
    exact h i j a

end SHIGURE.PolySupport
