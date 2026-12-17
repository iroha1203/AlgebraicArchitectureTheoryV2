import Formal.SHIGURE.Part4.Ariadne.WitnessListRepair

/-! # Enumerating the inclusion-minimal repair scopes of Theorem 11.8 -/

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
variable (fin : K.IsFinite)
include fin

/-- Theorem 11.8. The finite dual tests enumerate exactly the inclusion-minimal
repairable scopes. Finiteness of the candidate type lets the filter compare
each entry with every subset of the original candidate names. -/
theorem mem_minimal (S : Finset L.Candidate) :
    S ∈ minimal (B k L R lin) (demand k L R lin e) ↔
      Minimal (fun U => Nonempty (Repair H L U)) (S : Set L.Candidate) := by
  have test := mem_permitted k L R lin e fin
  rw [minimal, Finset.mem_filter]
  constructor
  · rintro ⟨hS, hmin⟩
    refine ⟨(test S).mp hS, ?_⟩
    intro U hU hsub
    obtain ⟨W, _, rfl⟩ := covers U
    exact Finset.coe_subset.mpr (hmin W ((test W).mpr hU) (Finset.coe_subset.mp hsub))
  · intro hS
    refine ⟨(test S).mpr hS.1, ?_⟩
    intro W hW hsub
    exact Finset.coe_subset.mp (hS.2 ((test W).mp hW) (Finset.coe_subset.mpr hsub))

end SHIGURE.Ariadne.WitnessList
