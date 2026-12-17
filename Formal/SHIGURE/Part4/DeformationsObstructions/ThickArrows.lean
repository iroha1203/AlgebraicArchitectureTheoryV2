import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSolutions
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSquare

/-! # Recover relative vertex labels from actual comparisons (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)
universe r s
variable (K : Cells.{w,t,r,s} V)

namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable (L : Layout K) (E : Set L.Candidate)
variable [∀ x, Module.Free k (P.A x)]
variable (a : S.Respects L) (e : (P.extend B).Aligned K)
  (h g : S.Solutions L E a)

/-- The relative arrows between solutions retain the entire vertex label. -/
abbrev Labels :=
  {b : (P.tensor (Kernel π)).vertices K L E //
    g.val = h.val + (P.tensor (Kernel π)).r0 K L E b}

/-- Testing a vertex identification between the corresponding actual lifts. -/
theorem arrow_iff (b : P.Gauge π) :
    ((∀ i ∈ L.P.vertices, ∀ x, (b i).val x = x) ∧
      P.Intertwines π (S.forget (S.objects L E a e h).val)
        (S.forget (S.objects L E a e g).val) b) ↔
    (∀ i ∈ L.P.vertices, P.gauges π b i = 0) ∧
      g.val.val = h.val.val + (P.tensor (Kernel π)).d0 (P.gauges π b) := by
  rw [S.objects_val,S.objects_val,S.intertwines_iff]
  exact and_congr (forall_congr' fun i => forall_congr' fun _ => P.stationary π b i) Iff.rfl

/-- The differential automatically vanishes on the locked edges because
both lifts keep the same reference operations there. -/
theorem preserves (b : (P.tensor (Kernel π)).C0)
    (hb : ∀ i ∈ L.P.vertices, b i = 0)
    (p : g.val.val = h.val.val + (P.tensor (Kernel π)).d0 b) :
    b ∈ (P.tensor (Kernel π)).vertices K L E := by
  refine ⟨hb,?_⟩
  have r := ((P.tensor (Kernel π)).allowed K L E).sub_mem g.val.property h.val.property
  rw [p,add_sub_cancel_left] at r
  exact r

end Source
end Core

end SHIGURE.AffineReduction
