import Formal.SHIGURE.Part4.Ariadne.TransversalRepair

/-! # Inclusion-minimal scopes in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.Transversal
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space
open Demand
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable {H : Frame K R} (e : L.P.Fixed H)
variable (fin : K.IsFinite)
include fin

/-- Theorem 11.8. The same subsets of the original candidate names
are minimal among repairs and among transversals of all dual supports.
Minimality compares sets by inclusion, without comparing their sizes. -/
theorem minimal_iff (S : Set L.Candidate) :
    Minimal (fun T => Nonempty (Repair H L T)) S ↔
      Minimal (fun T => T ∈ transversals (family k L R lin e)) S := by
  have eq : (fun T => Nonempty (Repair H L T)) =
      (fun T => T ∈ transversals (family k L R lin e)) :=
    funext fun T => propext (repair_iff k L R lin e fin T)
  rw [eq]

end SHIGURE.Ariadne.Transversal
