import Formal.SHIGURE.Part4.Ariadne.FreezeFieldImages
import Formal.SHIGURE.Part6.RepairObservation.Linear.Native
import Formal.SHIGURE.Part6.RepairObservation.Scope.Inclusion
import Formal.SHIGURE.Part6.RepairObservation.Scope.Free

/-! # Theorem 21.15 for the actual inputs of Construction 21.1

## Implementation notes

The relative face group stays fixed while the domain of the correction
map changes. Its image inclusion follows from the linear inclusion of
permitted cochains in Chapter 11. Solubility at the smaller scope comes
from an object of the actual repair groupoid through Proposition 21.2.
-/

namespace SHIGURE.Ariadne

open CategoryTheory Quiver Freeze Module Query Query.Decision
universe o a u v w t i j m n s r

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}

/-- The scope comparison of Theorem 21.15 on the actual relative
differentials. Including edge cochains leaves their face defect unchanged. -/
theorem Freeze.edgeD_range_mono (L : Layout K) {R : Selection p q X}
    {S T : Set L.Candidate} (st : S ⊆ T) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
    (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a) :
    (edgeD L k lin S).range ≤ (edgeD L k lin T).range := by
  rw [← edgeD_comp_includeEdges L st k lin]
  exact LinearMap.range_comp_le_range _ _

namespace InputFamily

variable {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  {S T : Set L.Candidate} (st : S ⊆ T)
  {I J : Type*} [AddCommGroup I] [Module k I] (A : P →ₗ[k] I) (b : I)
  (questions : J → Dual k P)
  {x : {v // A v = b}} (rep : Nonempty (Repair (F.frame x.val) L S))

local notation "U" => (F.correctionProblem L k lin C fixed aff S)
local notation "W" => (F.correctionProblem L k lin C fixed aff T)
local notation "Q" => (Correction.ask (fun v => A v = b) questions)

include same rep

include st in
/-- The two comparisons of sufficient sets in Theorem 21.15 for
the actual cochains in (21.1), for every subset of the question menu. -/
theorem scope_sufficient :
    {t : Set J | Selects (observe Q t) (fun v => (U).Decision v.val)} ⊆
      {t : Set J | Selects (observe Q t) (fun v => (W).Decision v.val)} ∧
    {t : Set J | Selects (observe Q t) (fun v => (U).Valid v.val)} =
      {t : Set J | Selects (observe Q t) (fun v => (W).Valid v.val)} := by
  have sol := (F.repair_iff L k lin same C fixed aff S x.val).mp rep
  have inc := edgeD_range_mono L st k lin
  exact ⟨(U).decisions_subset W inc rfl rfl A b questions sol,
    (U).numerical_sets_eq W inc rfl rfl A b questions sol⟩

include st in
/-- The same actual inputs and readings enter both adaptive optima.
Only the decisions can require fewer readings after enlargement. -/
theorem scope_counts :
    adaptiveCount Q (fun v => (W).Decision v.val) ≤
      adaptiveCount Q (fun v => (U).Decision v.val) ∧
    adaptiveCount Q (fun v => (U).Valid v.val) =
      adaptiveCount Q (fun v => (W).Valid v.val) := by
  have sol := (F.repair_iff L k lin same C fixed aff S x.val).mp rep
  have inc := edgeD_range_mono L st k lin
  exact ⟨(U).decision_count_anti W inc rfl rfl A b questions sol,
    (U).numerical_count_eq W inc rfl rfl A b questions sol⟩

local notation "All" => (Correction.ask (fun v => A v = b) (fun f : Dual k P => f))

/-- The full dual gives (21.13) with the projection and relative input
operator constructed directly from the defects in (21.1). -/
theorem scope_ranks [FiniteDimensional k P] :
    adaptiveCount All (fun v => (U).Decision v.val) =
      (finrank k (((F.projection L k lin S).comp
        (F.inputMap L k C fixed aff)).comp A.ker.subtype).range : ℕ∞) ∧
    adaptiveCount All (fun v => (U).Valid v.val) =
      (finrank k ((F.inputMap L k C fixed aff).comp A.ker.subtype).range : ℕ∞) := by
  have sol := (F.repair_iff L k lin same C fixed aff S x.val).mp rep
  exact ⟨(U).decision_count_dual A b sol, (U).numerical_count_dual A b sol⟩

end InputFamily
end SHIGURE.Ariadne
