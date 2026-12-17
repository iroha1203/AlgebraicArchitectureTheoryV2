import Formal.SHIGURE.Part4.Ariadne.DemandData

/-! # The always allowed remainder in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.Demand
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space

/-- Read the actual candidate value in the target kernel. -/
def read (d : L.Candidate) : G1 k L.P R →ₗ[k] R.A d.val.2.1 :=
  (LinearMap.proj d.val).comp (G1 k L.P R).subtype

variable [Fintype L.Candidate]

/-- Theorem 11.8. Sum the corrections on the finite candidate set. -/
def insertAll (y : ∀ d : L.Candidate, R.A d.val.2.1) : G1 k L.P R :=
  ∑ d, slot k L R d (y d)

/-- Distinct named candidates give independent entries, even when
they have the same endpoints. -/
theorem read_insertAll (y : ∀ d : L.Candidate, R.A d.val.2.1) (d : L.Candidate) :
    (insertAll k L R y).val d.val = y d := by
  change read k L R d (∑ b, slot k L R b (y b)) = y d
  rw [map_sum, Finset.sum_eq_single d]
  · exact slot_self k L R d (y d)
  · intro b _ h
    exact slot_other k L R b (y b) d.val (fun e => h (Subtype.ext e.symm))
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Removing every candidate from a relative correction leaves
exactly its always allowed part. -/
def rest (h : G1 k L.P R) : scope k L R ∅ :=
  ⟨h - insertAll k L R (fun d => h.val d.val), fun d _ => by
    change h.val d.val - (insertAll k L R (fun b => h.val b.val)).val d.val = 0
    rw [read_insertAll, sub_self]⟩

end SHIGURE.Ariadne.Demand
