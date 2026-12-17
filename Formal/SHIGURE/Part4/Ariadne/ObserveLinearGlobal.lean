import Formal.SHIGURE.Part4.Ariadne.ObserveLinearPull
import Formal.SHIGURE.Part4.Ariadne.SpaceTerms

/-! # A global linear witness when the ambient kernels are vector spaces -/

noncomputable section
namespace SHIGURE.Ariadne.Observation
open CategoryTheory Quiver
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) (S : Set L.Candidate) (U : Closed K) (A : Set U.edges)
  (k : Type o) [Field k] (M : ∀ x : U.vertices, Module k (R.A x.val))

variable [N : ∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (z : R.A e.1), R.edgeRho e (r • z) = r • R.edgeRho e z)
  (h : ∀ x, read L R S U x ∈ permitted L R U A)

/-- Linear restriction uses precisely the same face coordinates. -/
def linearRead : Space.G2 k L.P R →ₗ[k] Space.C2 k L.P U R :=
  { r2 L R U with map_smul' := fun _ _ => rfl }

variable {R} (H : Frame K R) (e : L.P.Fixed H)

include lin h in
/-- With linear ambient data the very same pullback can be taken in
the linear dual instead of the group of additive maps. -/
theorem linear (hne : localClass L U A H e ≠ 0) :
    ∃ f : Space.C2 k L.P U R →ₗ[k] k,
      (∀ z, f (localD L R U A z) = 0) ∧
      let g := f.comp (linearRead L R U k)
      g (L.P.defect H e) = 1 ∧ ∀ x, g (L.d1 R S x) = 0 := by
  obtain ⟨f,hz,hf,hg⟩ :=
    additive L S U A k (fun x => N x.val) h (fun a _ => lin a) H e hne
  exact ⟨f,hz,hf,hg⟩

end SHIGURE.Ariadne.Observation
