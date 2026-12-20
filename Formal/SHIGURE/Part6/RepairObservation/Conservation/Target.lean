import Formal.SHIGURE.Part6.RepairObservation.Conservation.MappingCone
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Transfer
import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization

/-! # Observing the full output over a specified repair in §21.9

## Implementation notes

For requests indexed by different targets, a successful reply is
tagged with the target of its endpoint comparison. Failure is a
separate reply. Consequently an observation fiber needs one common
target as soon as any request in it lifts. The cone detects exactly
which fibers have this requirement.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Target
open CategoryTheory Recovery ConstrainedChanges
universe u
variable {C D : CochainComplex Ab.{u} ℕ} {δ : C.X 2} {F : C ⟶ D}
  {A B : Type*} [Category* A] [Category* B] {P : A ⥤ B}
  (r : Reading P F δ) (k : B)
open Query

/-- A reply retains the target, its source repair and the specified isomorphism. -/
abbrev Reply (P : A ⥤ B) := Option (Σ b, EndpointFiber P b)

/-- A failure report is valid precisely when the whole endpoint fiber is empty. -/
def Valid (P : A ⥤ B) (k : B) : Reply P → Prop
  | none => IsEmpty (EndpointFiber P k)
  | some z => z.1 = k

/-- Success retains the requested endpoint exactly. -/
theorem valid_some (a : Σ b, EndpointFiber P b) : Valid P k (some a) ↔ a.1 = k := Iff.rfl

/-- Failure may be reported exactly at a nonzero lifting obstruction. -/
theorem valid_none (z : C.d 2 3 δ = 0) :
    Valid P k none ↔ Recovery.Cone.obstruction F z (r.target.obj k) ≠ 0 :=
  (not_nonempty_iff.symm.trans (r.nonempty_iff k z).not)

/-- A supplied witness is a valid success and excludes a failure report. -/
theorem success (x : EndpointFiber P k) : Valid P k (some ⟨k,x⟩) ∧ ¬ Valid P k none :=
  ⟨rfl, fun h => h.false x⟩

/-- No successful reply can replace a genuine failure report. -/
theorem failure (h : IsEmpty (EndpointFiber P k)) :
    Valid P k none ∧ ∀ a, ¬ Valid P k (some a) := by
  refine ⟨h, ?_⟩
  rintro ⟨b,x⟩ e
  change b = k at e
  subst b
  exact h.false x

variable {U Y : Type*} (q : U → Y) (b : U → B)

/-- A single observed answer serves the whole fiber exactly when each
soluble request fixes the target of all other requests in that fiber. -/
theorem selects_iff (P : A ⥤ B) :
    Selects q (fun u => Valid P (b u)) ↔
      ∀ x y, q x = q y → Nonempty (EndpointFiber P (b x)) → b x = b y := by
  rw [Query.selects_iff]
  constructor
  · rintro h x y e ⟨a⟩
    obtain ⟨c, hc⟩ := h ⟨q x, x, rfl⟩
    cases c with
    | none => exact ((success (b x) a).2 (hc x rfl)).elim
    | some c => exact ((valid_some _ c).mp (hc x rfl)).symm.trans ((valid_some _ c).mp (hc y e.symm))
  · intro h v
    by_cases h' : ∃ x, q x = v.val ∧ Nonempty (EndpointFiber P (b x))
    · obtain ⟨x, hx, ⟨a⟩⟩ := h'
      exact ⟨some ⟨b x, a⟩, fun y hy => h x y (hx.trans hy.symm) ⟨a⟩⟩
    · exact ⟨none, fun x hx => (not_nonempty_iff.mp fun a => h' ⟨x, hx, a⟩)⟩

/-- Test sufficiency for a family of specified outputs by the original mapping cone. -/
theorem selects_iff_cone (z : C.d 2 3 δ = 0) :
    Selects q (fun u => Valid P (b u)) ↔
      ∀ x y, q x = q y → Recovery.Cone.obstruction F z (r.target.obj (b x)) = 0 → b x = b y := by
  rw [selects_iff]
  simp only [r.nonempty_iff _ z]

/-- When Theorem 11.22 supplies an equivalence every target lifts, and the
whole output is selectable exactly when the target itself is determined. -/
theorem selects_of_equivalence (P : A ⥤ B) [P.IsEquivalence] :
    Selects q (fun u => Valid P (b u)) ↔ Sufficient q b := by
  rw [selects_iff]
  exact ⟨fun h x y e => h x y e (lifts P _), fun h _ _ e _ => h e⟩

end SHIGURE.Ariadne.Conservation.Target
