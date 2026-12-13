import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSheafEndpointExample

/-! # The strict image of the swap on the integral model

## Implementation notes

Evaluate at a constant value so only changing the allowed singleton
matters. Use full faithfulness to track the very same syntax loop.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample.ArithmeticTest

open CategoryTheory PolynomialCandidateIndexedExecution PolynomialSupportedTerminals DiagramLaws

local notation "G" => independentLawfulGroupoid translations integral
local notation "laws" => (fun _ : Loops => stateLaws 2)
local notation "gate" => sheafLocus laws translations prescription
variable (side : EndpointChoice)
local notation "edgeMap" => gatedIndependentIndexedEdge translations integral gate signEdge
local notation "F" => (edgeMap ⋙ EndpointChoice.functor side _)
local notation "a" => Functor.obj F doublingAdmitted
local notation "test" => CategoryTheory.Functor.obj
  (CategoryTheory.Functor.const (EndpointFiber F a)) (Discrete.mk true)

/-- Detection lemma for Corollary 8.9. Faithfulness of the strictification equivalence distinguishes
the integral swap from the identity after transport. -/
private theorem stays_nontrivial {A B : Type*} [Category* A] [Category* B]
    (e : A ≌ B) {x : A} {f : x ⟶ x} (ne : f ≠ 𝟙 _) : e.functor.map f ≠ 𝟙 _ :=
  fun h => ne (e.functor.map_injective (h.trans (e.functor.map_id _).symm))

/-- Corollary 8.9. The actual expanded strict presentation keeps the
nonidentity comparison, while the disjoint singleton excludes all solutions. -/
theorem strict_doubling :
    letI := G
    let e := sheafSolutions laws translations prescription signEdge side a test {true}
    let s := sheafStrict laws translations prescription signEdge side a test {true}
    (∃ (y : EvaluatedFiber test {true}) (m : y ⟶ y),
        s.functor.map (e.inverse.map m) ≠ 𝟙 _) ∧
      ¬ Nonempty (EvaluatedFiber ((strictEndpointPresentation edgeMap side a).functor ⋙ test)
        {false}) := by
  letI := G
  intro e s
  constructor
  · obtain ⟨y, m, _, _, ne⟩ := doublingSolutionLoop side test {true} (Set.mem_singleton true)
    exact ⟨y, m, stays_nontrivial s ne⟩
  · rintro ⟨w⟩
    have h : true = w.snd.as.val := Discrete.eq_of_hom w.iso.hom
    have he : true = false := h.trans (Set.mem_singleton_iff.mp w.snd.as.property)
    cases he

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample.ArithmeticTest
