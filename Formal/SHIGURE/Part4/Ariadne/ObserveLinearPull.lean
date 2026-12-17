import Formal.SHIGURE.Part4.Ariadne.ObserveLinearSeparate

/-! # Pulling the normalized witness back to an arbitrary global presentation -/

noncomputable section
namespace SHIGURE.Ariadne.Observation
open CategoryTheory Quiver
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) (S : Set L.Candidate) (U : Closed K) (A : Set U.edges)
  (k : Type o) [Field k] (M : ∀ x : U.vertices, Module k (R.A x.val))

variable (h : ∀ x, read L R S U x ∈ permitted L R U A)

include h in
/-- The same observed functional works after restriction in every ambient
presentation satisfying the permission condition. -/
theorem pull (f : LocalKernel.C2 L.P U R →+ k)
    (hz : ∀ z, f (localD L R U A z) = 0) :
    ∀ x, f (r2 L R U (L.d1 R S x)) = 0 := by
  intro x
  rw [commutes L R S U A h,hz]

variable (lin : ∀ (e : Edge V) (he : e ∈ U.edges) (r : k) (z : R.A e.1),
    R.edgeRho e (scale R U k M (U.edge e he).1 r z) =
      scale R U k M (U.edge e he).2 r (R.edgeRho e z))

variable {R} (H : Frame K R) (e : L.P.Fixed H)

include lin h in
/-- Theorem 11.24. The composite is additive with no scalar action
assumed on vertices outside the observed presentation. -/
theorem additive (hne : localClass L U A H e ≠ 0) :
    letI := faceModule L R U k M
    ∃ f : LocalKernel.C2 L.P U R →ₗ[k] k,
      (∀ z, f (localD L R U A z) = 0) ∧
      let g := f.toAddMonoidHom.comp (r2 L R U)
      g (L.P.defect H e) = 1 ∧ ∀ x, g (L.d1 R S x) = 0 := by
  letI := faceModule L R U k M
  obtain ⟨f,hf,hz⟩ := witness L U A k M lin H e hne
  exact ⟨f,hz,hf,pull L R S U A k h f.toAddMonoidHom hz⟩

end SHIGURE.Ariadne.Observation
