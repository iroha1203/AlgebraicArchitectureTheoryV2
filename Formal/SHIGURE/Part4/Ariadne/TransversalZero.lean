import Formal.SHIGURE.Part4.Ariadne.TransversalRepair

/-! # Zero demand and the empty repair scope in Theorem 11.8 -/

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

/-- Theorem 11.8. No linear functional detects a zero demand, so the
family of obstruction supports is empty. -/
theorem family_zero (h : demand k L R lin e = 0) :
    family k L R lin e = ∅ := by
  rw [family, h]
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨f, hf, _⟩
  exact hf (map_zero f)

/-- Theorem 11.8. For zero demand the empty scope is the unique
inclusion-minimal scope permitting an actual repair. -/
theorem minimal_zero (fin : K.IsFinite) (h : demand k L R lin e = 0)
    (S : Set L.Candidate) :
    Minimal (fun U => Nonempty (Repair H L U)) S ↔ S = ∅ := by
  have h0 : Nonempty (Repair H L ∅) := by
    rw [Transversal.repair_iff k L R lin e fin, family_zero k L R lin e h]
    intro U hU
    exact (Set.notMem_empty U hU).elim
  constructor
  · intro hS
    exact Set.subset_empty_iff.mp (hS.2 h0 (Set.empty_subset S))
  · rintro rfl
    exact ⟨h0, fun {_} _ _ => Set.empty_subset _⟩

end SHIGURE.Ariadne.Transversal
