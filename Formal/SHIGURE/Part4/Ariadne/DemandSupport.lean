import Formal.SHIGURE.Part4.Ariadne.DemandMaps
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery

/-! # Global support and the signed repair equation in Theorem 11.8 -/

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
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

/-- The always allowed image lies in every permitted image. -/
theorem always_le (S : Set L.Candidate) :
    LinearMap.range (D k L R lin) ≤ image k L R lin S := by
  rintro _ ⟨x, rfl⟩
  exact ⟨x.val, fun d _ => x.property d (Set.notMem_empty d), rfl⟩

/-- A single permitted insertion belongs to the original scope. -/
theorem slot_mem {S : Set L.Candidate} (d : L.Candidate) (hd : d ∈ S)
    (a : R.A d.val.2.1) : slot k L R d a ∈ scope k L R S :=
  fun b hb => slot_other k L R d a b.val (fun h => hb ((Subtype.ext h : b = d).symm ▸ hd))

/-- The fixed face condition makes the negative defect relative.
Its membership in the permitted image realizes the actual lifts. -/
theorem repair_image {H : Frame K R} (e : L.P.Fixed H) (S : Set L.Candidate) :
    Nonempty (Repair H L S) ↔ -L.P.defect H e ∈ image k L R lin S := by
  rw [(repairEquiv H L S).nonempty_congr]
  constructor
  · rintro ⟨a⟩
    exact ⟨⟨a.h.val, a.h.property.1⟩, a.h.property.2, Subtype.ext a.equation⟩
  · rintro ⟨h, hs, he⟩
    exact ⟨⟨⟨h.val, (mem_scope k L R S h).mp hs⟩, congrArg Subtype.val he⟩⟩

end SHIGURE.Ariadne.Demand
