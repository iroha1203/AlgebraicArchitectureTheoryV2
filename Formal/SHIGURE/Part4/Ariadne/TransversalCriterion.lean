import Formal.SHIGURE.Part4.Ariadne.TransversalSeparate

/-! # Transversals of all obstruction supports in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.Transversal
universe u v w t
variable {k : Type u} [Field k] {I : Type v} {A : I → Type w}
  [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
  {Q : Type t} [AddCommGroup Q] [Module k Q]
  (B : ∀ i, A i →ₗ[k] Q) (o : Q)

/-- Theorem 11.8. A demand belongs to the available image exactly
when every functional detecting it detects some permitted candidate. -/
theorem criterion (S : Set I) :
    o ∈ total B S ↔ S ∈ transversals (witnesses B o) := by
  constructor
  · rintro ho _ ⟨f, hf, rfl⟩
    by_contra h
    exact hf (vanishes B S f h ho)
  · intro h
    by_contra he
    obtain ⟨f, hf, hz⟩ := separate B o S he
    obtain ⟨d, hd, ha⟩ := h (support B f) ⟨f, by rw [hf]; exact one_ne_zero, rfl⟩
    exact ha (hz d hd)

end SHIGURE.Ariadne.Transversal
