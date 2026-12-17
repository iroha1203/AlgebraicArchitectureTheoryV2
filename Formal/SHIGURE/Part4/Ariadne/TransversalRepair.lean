import Formal.SHIGURE.Part4.Ariadne.TransversalCriterion
import Formal.SHIGURE.Part4.Ariadne.DemandCriterion

/-! # The dual classification of actual repair scopes in Theorem 11.8 -/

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

/-- Theorem 11.8. The obstruction supports for the given relative
face demand and the actual named edge kernels. -/
def family (e : L.P.Fixed H) : Set (Set L.Candidate) :=
  witnesses (B k L R lin) (demand k L R lin e)

variable (fin : K.IsFinite)
include fin

/-- Theorem 11.8. For a finite presentation with linear transport,
a scope permits a repair exactly when it hits every dual support. -/
theorem repair_iff (S : Set L.Candidate) :
    Nonempty (Repair H L S) ↔ S ∈ transversals (family k L R lin e) :=
  (Demand.repair_iff k L R lin fin e S).trans
    (criterion (B k L R lin) (demand k L R lin e) S)

end SHIGURE.Ariadne.Transversal
