import Formal.SHIGURE.Part4.HomologicalFoundations.TorSequence

/-!
# Projective representatives for the connecting map (Theorem 12.9)

A projective cover of the cycles is sufficient to compare morphisms
out of homology. Its composite with the projection onto homology is epic.
-/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory Limits HomologicalComplex

universe u
variable {C : Type u} [Category C] [Abelian C] [EnoughProjectives C]
  {T : ShortComplex (ChainComplex C ℕ)} (h : T.ShortExact)

include h in
/-- Supply the lifts for the snake computation of a connecting map, with
a common test object surjecting onto homology. -/
theorem representatives (n : ℕ) :
    ∃ (A : C) (z : A ⟶ T.X₃.X (n+1)) (hz : z ≫ T.X₃.d (n+1) n = 0)
      (b : A ⟶ T.X₂.X (n+1)) (a : A ⟶ T.X₁.X n),
      b ≫ T.g.f (n+1) = z ∧
      a ≫ T.f.f n = b ≫ T.X₂.d (n+1) n ∧
      Epi (T.X₃.liftCycles z n (by simp) hz ≫ T.X₃.homologyπ (n+1)) := by
  haveI := h.epi_g
  haveI := h.mono_f
  let q := Projective.π (T.X₃.cycles (n+1))
  let z := q ≫ T.X₃.iCycles (n+1)
  have hz : z ≫ T.X₃.d (n+1) n = 0 := by simp [z]
  let b := Projective.factorThru z (T.g.f (n+1))
  have hb : b ≫ T.g.f (n+1) = z := Projective.factorThru_comp _ _
  have ha : (b ≫ T.X₂.d (n+1) n) ≫ T.g.f n = 0 := by
    rw [Category.assoc, ← T.g.comm, ← Category.assoc, hb, hz]
  have he := (h.map (eval C _ n)).exact
  haveI := (h.map (eval C _ n)).mono_f
  refine ⟨_, z, hz, b, he.lift _ ha, hb, he.lift_f _ ha, ?_⟩
  have eq : T.X₃.liftCycles z n (by simp) hz = q := by
    rw [← cancel_mono (T.X₃.iCycles (n+1)), liftCycles_i]
  rw [eq]
  infer_instance

end SHIGURE.DerivedTensor.FlatChange
