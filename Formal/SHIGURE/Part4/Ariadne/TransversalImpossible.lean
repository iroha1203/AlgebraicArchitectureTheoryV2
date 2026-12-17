import Formal.SHIGURE.Part4.Ariadne.TransversalRepair

/-! # Dual witnesses when all candidates fail in Theorem 11.8 -/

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

/-- Theorem 11.8. If even the full scope admits no repair, a functional
taking value one on the demand annihilates every candidate image. -/
theorem empty_support (h : ¬ Nonempty (Repair H L Set.univ)) :
    ∅ ∈ family k L R lin e := by
  have hn := mt (Demand.repair_iff k L R lin fin e Set.univ).mpr h
  obtain ⟨f, hf, hz⟩ := separate (B k L R lin) (demand k L R lin e) Set.univ hn
  refine ⟨f, by rw [hf]; exact one_ne_zero, Set.eq_empty_of_forall_notMem ?_⟩
  intro d hd
  exact hd (hz d (Set.mem_univ d))

/-- Theorem 11.8. When the full scope fails, no scope can meet
the empty support in the witness family. -/
theorem no_transversal (h : ¬ Nonempty (Repair H L Set.univ)) :
    transversals (family k L R lin e) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro S hS
  obtain ⟨d, _, hd⟩ := hS ∅ (empty_support k L R lin e fin h)
  exact Set.notMem_empty d hd

end SHIGURE.Ariadne.Transversal
