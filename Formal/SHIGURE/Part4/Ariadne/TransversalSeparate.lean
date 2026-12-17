import Formal.SHIGURE.Part4.Ariadne.TransversalData

/-! # Separating a demand from the available images in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.Transversal
universe u v w t
variable {k : Type u} [Field k] {I : Type v} {A : I → Type w}
  [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
  {Q : Type t} [AddCommGroup Q] [Module k Q]
  (B : ∀ i, A i →ₗ[k] Q) (o : Q)

/-- Theorem 11.8. Quotienting by the candidate images leaves a nonzero
class. A dual vector taking value one on this class gives the required
normalized witness on the original obstruction space. -/
theorem separate (S : Set I) (h : o ∉ total B S) :
    ∃ f : Module.Dual k Q, f o = 1 ∧ ∀ d ∈ S, f.comp (B d) = 0 := by
  have hn : (total B S).mkQ o ≠ 0 := by
    rw [Ne, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact h
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one k hn
  refine ⟨g.comp (total B S).mkQ, hg, fun d hd => LinearMap.ext fun a => ?_⟩
  have le : LinearMap.range (B d) ≤ total B S :=
    le_iSup_of_le d (le_iSup_of_le hd le_rfl)
  have hz : (total B S).mkQ (B d a) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact le ⟨a, rfl⟩
  change g ((total B S).mkQ (B d a)) = 0
  rw [hz, map_zero]

/-- A witness missed by the scope annihilates the whole candidate sum. -/
theorem vanishes (S : Set I) (f : Module.Dual k Q)
    (h : ¬ (S ∩ support B f).Nonempty) : total B S ≤ LinearMap.ker f := by
  refine iSup_le fun d => iSup_le fun hd => ?_
  have hz : f.comp (B d) = 0 := by
    by_contra he
    exact h ⟨d, hd, he⟩
  rintro _ ⟨a, rfl⟩
  exact LinearMap.congr_fun hz a

end SHIGURE.Ariadne.Transversal
