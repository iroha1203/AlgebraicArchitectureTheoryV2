import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Roots
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Etale
import Formal.SHIGURE.Part5.Numbering.NumberRadical

/-! # The two geometric lifts in Example 20.11

## Implementation notes

The two signs are exhibited on the lifted coordinates and are distinct
by the characteristic assumption of Part V. Count both the actual
morphism lifts and the points of the base-changed scheme. The base
field itself need not be algebraically closed for these geometric tests.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat
open SHIGURE.Diagnostic.Numbering
universe u
variable (k : Type u) [Field k] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ torus k)

/-- The two actual lifts have opposite nonzero coordinates and exhaust
the fiber over the given geometric point. -/
theorem two_signs (h₂ : (2 : k) ≠ 0) :
    ∃ y z : Fiber x (square k), y ≠ z ∧
      (Spec.preimage z.val).hom (parameter k) = -(Spec.preimage y.val).hom (parameter k) ∧
      ∀ a, a = y ∨ a = z := by
  let b := (Spec.preimage x).hom
  let e := roots k b x (Spec.map_preimage x)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (b (parameter k)) zero_lt_two
  let y := e.symm ⟨w,hw⟩
  let z := e.symm ⟨-w,by rw [neg_sq, hw]⟩
  have ey : (e y).val = w := congrArg Subtype.val (e.apply_symm_apply _)
  have ez : (e z).val = -w := congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨y,z,?_,?_,?_⟩
  · intro hyz
    exact radical_ne_neg b h₂ hw
      (ey.symm.trans ((congrArg (fun a => (e a).val) hyz).trans ez))
  · rw [← roots_apply k b x (Spec.map_preimage x),
      ← roots_apply k b x (Spec.map_preimage x)]
    exact ez.trans (congrArg Neg.neg ey.symm)
  · intro a
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((e a).property.trans hw.symm) with ha | ha
    · exact .inl (e.injective (Subtype.ext (ha.trans ey.symm)))
    · exact .inr (e.injective (Subtype.ext (ha.trans ez.symm)))

/-- The geometric fiber of the squaring map contains exactly two lifts. -/
theorem two_lifts (h₂ : (2 : k) ≠ 0) : Nat.card (Fiber x (square k)) = 2 :=
  (Nat.card_congr (rootFiber k x)).trans (card_radical_at k x h₂)

/-- The actual scheme-theoretic pullback has exactly two underlying points. -/
theorem two_points (h₂ : (2 : k) ≠ 0) :
    Nat.card (pullback x (square k)).carrier = 2 := by
  letI := finite k
  exact (Nat.card_congr (points x (square k))).symm.trans (two_lifts k x h₂)

include x in
/-- In characteristic two the quadratic root scheme test detects that
the same squaring map is not étale. -/
theorem ramified (h₂ : (2 : k) = 0) : ¬ Etale (square k) := by
  intro he
  apply not_etale_radical_of_two_eq_zero k x h₂
  rw [← Iso.inv_hom_id_assoc (radicalLaurentIso k) (FiniteRoot.projection _),
    radicalLaurentIso_projection]
  change Etale ((radicalLaurentIso k).inv ≫ square k)
  infer_instance

end SHIGURE.Query.Geometric
