import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafIso
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafFppf
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelPullback

/-! # The Law condition on pulled and isomorphic sheaf models -/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

variable {k : Type u} [CommRing k] {X T T' : Scheme.{u}} {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial]

namespace SheafPolynomialStructure

variable (A : SheafPolynomialStructure X sig) (c : k →+* Γ(X, ⊤))
  {Δ : List sig.SortType} {s : sig.SortType}

/-- Test pullback of an actual model evaluates Definition 6.1 with the pulled scalars. -/
theorem satisfiesLaw_pullback_iff {Y : Scheme.{u}} (f : Y ⟶ X) (L : PolynomialLaw k sig Δ s) :
    (A.pullback f).SatisfiesLaw (f.appTop.hom.comp c) L ↔
      ∀ (T : Scheme.{u}) (g : T ⟶ Y), (A.arithmetic c (g ≫ f)).Satisfies L := by
  apply forall_congr'
  intro T
  apply forall_congr'
  intro g
  exact satisfies_iff_testIso _ _ (A.pullbackTestStructureIso f T g)
    (fun t => (Scheme.Modules.pullbackComp g f).hom.app (A.carrier t))
    (fun _ _ => rfl) (fun _ => rfl) L

/-- Descent tests the original pullback models, with the actual coefficient maps on the cover. -/
theorem satisfiesLaw_iff_cover (cover : FppfCover.{u,v} X) (L : PolynomialLaw k sig Δ s)
    (qc : IsQuasiCoherentModule (A.carrier s)) :
    A.SatisfiesLaw c L ↔ ∀ i,
      (A.pullback (cover.f i)).SatisfiesLaw ((cover.f i).appTop.hom.comp c) L := by
  rw [A.satisfiesLaw_iff_fppf c cover L qc]
  exact forall_congr' fun i => (A.satisfiesLaw_pullback_iff c (cover.f i) L).symm

end SheafPolynomialStructure

variable {P : Theory.{u}} [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {n : P.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds P.signature}
  {Δ : List P.signature.SortType} {s : P.signature.SortType}

/-- A comparison of actual sheaf models preserves and reflects every arithmetic Law. -/
theorem SheafPolynomialModel.satisfiesLaw_iff_iso
    {A B : SheafPolynomialModel X P n d} (e : A ≅ B)
    (c : k →+* Γ(X, ⊤)) (L : PolynomialLaw k P.signature Δ s) :
    A.str.SatisfiesLaw c L ↔ B.str.SatisfiesLaw c L := by
  apply forall_congr'
  intro T
  apply forall_congr'
  intro g
  exact SheafPolynomialStructure.satisfies_iff_testIso c c
    (P.modelProperty.ι.mapIso ((sheafPolynomialEvaluation T g).mapIso e))
    (fun t => (Scheme.Modules.pullback g).map (e.hom.onSort t))
    (fun _ _ => rfl) (fun _ => rfl) L

end SHIGURE.PolynomialRealizations
