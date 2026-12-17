import Formal.SHIGURE.Part4.Ariadne.ObserveLinearImage
import Formal.SHIGURE.Part4.Ariadne.ObserveInputQuotient
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A normalized local witness for Theorem 11.24 -/

noncomputable section
namespace SHIGURE.Ariadne.Observation
open CategoryTheory Quiver
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) (S : Set L.Candidate) (U : Closed K) (A : Set U.edges)
  (k : Type o) [Field k] (M : ∀ x : U.vertices, Module k (R.A x.val))

variable (lin : ∀ (e : Edge V) (he : e ∈ U.edges) (r : k) (z : R.A e.1),
    R.edgeRho e (scale R U k M (U.edge e he).1 r z) =
      scale R U k M (U.edge e he).2 r (R.edgeRho e z))

/-- Separation by a normalized functional on the original space. -/
theorem separate {Y : Type*} [AddCommGroup Y] [Module k Y] (D : Submodule k Y)
    {y : Y} (h : y ∉ D) : ∃ f : Y →ₗ[k] k, f y = 1 ∧ ∀ z ∈ D, f z = 0 := by
  have hn : D.mkQ y ≠ 0 := by
    rw [Ne, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact h
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one k hn
  refine ⟨g.comp D.mkQ,hg,fun z hz => ?_⟩
  change g (D.mkQ z) = 0
  rw [show D.mkQ z = 0 by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact hz, map_zero]

variable {R} (H : Frame K R) (e : L.P.Fixed H)

include lin in
/-- Nonvanishing in the additive quotient suffices to separate the actual
local defect by a linear functional on the observed piece. -/
theorem witness (hne : localClass L U A H e ≠ 0) :
    letI := faceModule L R U k M
    ∃ f : LocalKernel.C2 L.P U R →ₗ[k] k,
      f (LocalKernel.defect L.P U H e) = 1 ∧ ∀ z, f (localD L R U A z) = 0 := by
  letI := faceModule L R U k M
  have h : LocalKernel.defect L.P U H e ∉ image L R U A k M lin := by
    intro h
    exact hne ((QuotientAddGroup.eq_zero_iff _).mpr h)
  obtain ⟨f,hf,hz⟩ := separate k _ h
  exact ⟨f,hf,fun z => hz _ ⟨z,rfl⟩⟩

end SHIGURE.Ariadne.Observation
