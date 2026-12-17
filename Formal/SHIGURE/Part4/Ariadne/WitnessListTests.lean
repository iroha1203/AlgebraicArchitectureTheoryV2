import Formal.SHIGURE.Part4.Ariadne.WitnessListData

/-! # Matching the dual support tests of Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.WitnessList
universe u v w t
variable {k : Type u} [Field k] {I : Type v} {A : I → Type w}
  [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
  {Q : Type t} [AddCommGroup Q] [Module k Q]
  (B : ∀ i, A i →ₗ[k] Q) (o : Q)
  [Fintype I] [DecidableEq I] [DecidableEq k] [∀ d, Fintype (A d)]
  [Fintype (Module.Dual k Q)]

/-- Each scope appears regardless of the base field. -/
theorem mem_scopes {J : Type v} [Fintype J] (S : Finset J) : S ∈ scopes J :=
  Finset.mem_powerset.mpr (Finset.subset_univ _)

/-- Any set of candidate names has an entry in the scope list. -/
theorem covers {J : Type v} [Fintype J] (S : Set J) :
    ∃ T ∈ scopes J, (T : Set J) = S := by
  classical
  exact ⟨S.toFinset, mem_scopes _, Set.coe_toFinset S⟩

/-- Theorem 11.8. No normalization or support identification removes
any detecting functional from the vector list. -/
theorem mem_vectors (f : Module.Dual k Q) : f ∈ vectors o ↔ f o ≠ 0 := by
  simp only [vectors, Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq I] [Fintype (Module.Dual k Q)] in
/-- Exhausting the finite input space detects precisely the nonzero
compositions defining the support. -/
theorem mark_eq (f : Module.Dual k Q) :
    (mark B f : Set I) = Transversal.support B f := by
  ext d
  simp only [Finset.mem_coe, mark, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha⟩ hz
    exact ha (LinearMap.congr_fun hz a)
  · intro h
    by_contra! he
    exact h (LinearMap.ext he)

end SHIGURE.Ariadne.WitnessList
