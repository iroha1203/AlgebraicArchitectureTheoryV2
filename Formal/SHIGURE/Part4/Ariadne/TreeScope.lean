import Formal.SHIGURE.Part4.Ariadne.TreeRun
import Formal.SHIGURE.Part4.Ariadne.RecodeRestriction

/-! # Comparison diagrams commute with enlarging the permitted set -/

noncomputable section
namespace SHIGURE.Ariadne.Tree
open Level Assembly Recode Reassemble CategoryTheory Quiver
universe b l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {J : Type l} {I P Q : Type b}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)] [∀ x, FiniteDimensional k (R.A x)]
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (L : Layout K) (H : Frame K R) (e : L.P.Fixed H) (fin : K.IsFinite)
  (U : J → Closed K) (h : Closed.Covers U) (S : Set L.Candidate) {σ : J → I} {τ : J → P}
open Unify

/-- Theorem 11.7, steps 2 and 4. For the same original closed cover and
an inclusion of allowed sets, the order and the point at which permissions are
enlarged may be changed. -/
theorem widen_route (t t' : Forest σ τ) {T : Set L.Candidate} (inc : S ⊆ T) :
    widen (nodes k lin L H e fin U σ) inc ⋙ (route k lin L H e fin U h T t).run =
      (route k lin L H e fin U h S t').run ⋙ widen (nodes k lin L H e fin U τ) inc := by
  rw [Path.direct, Path.direct]
  exact cross_natural (nodes k lin L H e fin U σ) (outside U σ) (covers U σ h)
    (nodes k lin L H e fin U τ) (outside U τ) (covers U τ h) inc

end SHIGURE.Ariadne.Tree
