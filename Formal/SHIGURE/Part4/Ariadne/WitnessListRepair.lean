import Formal.SHIGURE.Part4.Ariadne.WitnessListSupports
import Formal.SHIGURE.Part4.Ariadne.TransversalRepair

/-! # The passing scopes for an actual presentation in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.WitnessList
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
variable [Fintype L.Candidate] [DecidableEq L.Candidate] [DecidableEq k]
  [∀ d : L.Candidate, Fintype (R.A d.val.2.1)]
  [Fintype (Module.Dual k (O k L R lin))]

/-- Theorem 11.8. List scopes on which no dual witness prevents
repair of the given face defect. -/
def permitted (e : L.P.Fixed H) : Finset (Finset L.Candidate) :=
  passing (B k L R lin) (demand k L R lin e)

variable (fin : K.IsFinite)
include fin

/-- Theorem 11.8. The finite support tests retain precisely the
scopes admitting actual operations and lifts. -/
theorem mem_permitted (S : Finset L.Candidate) :
    S ∈ permitted k L R lin e ↔ Nonempty (Repair H L S) :=
  (mem_passing (B k L R lin) (demand k L R lin e) S).trans
    (Transversal.repair_iff k L R lin e fin S).symm

end SHIGURE.Ariadne.WitnessList
