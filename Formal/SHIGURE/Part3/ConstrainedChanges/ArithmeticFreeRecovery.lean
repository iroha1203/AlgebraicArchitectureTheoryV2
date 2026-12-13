import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticFreeEndpointExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialMixedTerminalExamples

/-! # The arrow recovered on the two rank-one translations

## Implementation notes

Recover the chosen arrow and its strict expansion using the very same
counit, so it is unnecessary to choose a second lift in the strict model.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLawExample.Endpoint

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals PolynomialMixedTerminalExamples PolynomialIndexedMixedFixture
  PolynomialIndexedMixedNativeExample DiagramLaws

attribute [local instance] twoIndices original

/-- The same comparison recovers a specified arrow and its image under expansion. -/
private theorem recover_arrow {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (e : A ≌ B) (r : B ⥤ C) {x y : B} (m : x ⟶ y) :
    e.counitIso.inv.app x ≫ e.functor.map (e.inverse.map m) ≫ e.counitIso.hom.app y = m ∧
    r.map (e.counitIso.inv.app x) ≫ r.map (e.functor.map (e.inverse.map m)) ≫
      r.map (e.counitIso.hom.app y) = r.map m := by
  have h : e.counitIso.inv.app x ≫ e.functor.map (e.inverse.map m) ≫
      e.counitIso.hom.app y = m := by
    exact (e.counitIso.inv.naturality_assoc m (e.counitIso.hom.app y)).symm.trans
      (by rw [Iso.inv_hom_id_app, Category.comp_id]; rfl)
  exact ⟨h, by simpa only [CategoryTheory.Functor.map_comp] using congrArg r.map h⟩

local notation "edgeMap" => (ObjectProperty.ι (indexedModels (R := ℤ) (tests 2) originalIndex) ⋙
  FinitePolynomialConditional.edgeReadout (R := ℤ) spec shape (fun _ => rfl) originalIndex edge)
local notation "F" => (edgeMap ⋙ EndpointChoice.source.functor _)
local notation "fixed" => Functor.obj F (withTests true)

/-- Corollary 8.9 on the mixed comparison. The same syntax arrow recovers
the actual comparison with its triangle and its strict expanded image. -/
theorem mixed_recovered_in_both :
    let x := (includeGoodEvaluation evaluation allowed).obj ⟨positive, marked_good.1⟩
    let y := (includeGoodEvaluation evaluation allowed).obj ⟨negative, marked_good.2⟩
    let e := freeSolutions (R := ℤ) (tests 2) originalIndex edge .source fixed evaluation allowed
    let s := freeStrict (R := ℤ) (tests 2) originalIndex edge .source fixed evaluation allowed
    let r := (evaluatedPresentation (strictEndpointPresentation edgeMap .source fixed)
      evaluation allowed).inverse
    ∃ (m : x ⟶ y) (a : e.inverse.obj x ⟶ e.inverse.obj y),
      m.fst.fst = mixed ∧
      e.counitIso.inv.app x ≫ e.functor.map a ≫ e.counitIso.hom.app y = m ∧
      r.map (e.counitIso.inv.app x) ≫ s.functor.map a ≫ r.map (e.counitIso.hom.app y) =
        r.map m := by
  intro x y e s r
  let m := evaluatedHomEquiv evaluation allowed x y comparison
  exact ⟨m, e.inverse.map m, rfl, recover_arrow e r m⟩

end SHIGURE.ConstrainedChanges.DiagramLawExample.Endpoint
