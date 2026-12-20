import Formal.SHIGURE.Part6.RepairObservation.Conservation.Table

/-! # The two forms of the order table in Example 21.18

## Implementation notes

A fixed vertex space kills the first factor of Example 11.14.
In Examples 11.15 and 11.16 the absence of faces kills the third.
Cancellation in the product formula determines the remaining factor
once the native class and frozen orders have been calculated.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (S : Set L.Candidate)
variable (H : Frame K R) [Finite (L.C1 R Set.univ)] (a b : L.Candidate)

/-- The class and frozen counts for a fixed vertex space determine
the actual third factor for each scope. -/
theorem fixed_orders [Subsingleton (L.C0 R Set.univ)]
    (h : four a b (fun T => Nat.card (L.H1 T H)) = (3, 3, 3, 9))
    (v : four a b (fun T => Nat.card (Values L T R)) = (9, 3, 3, 1)) :
    four a b (fun T => orders L T H) =
      ((1,3,3,9), (1,3,1,3), (1,3,1,3), (1,1,1,1)) := by
  have full : Nat.card (L.H1 Set.univ H) = 9 := congrArg (fun r => r.2.2.2) h
  have none : Nat.card (L.H1 ∅ H) = 3 := congrArg Prod.fst h
  have first : Nat.card (L.H1 {a} H) = 3 := congrArg (fun r => r.2.1) h
  have second : Nat.card (L.H1 {b} H) = 3 := congrArg (fun r => r.2.2.1) h
  refine Prod.ext (fixed_row L ∅ H (u := 3) (t := 3) ?_ (by decide) (congrArg Prod.fst v))
    (Prod.ext (fixed_row L {a} H (u := 3) (t := 1) ?_ (by decide) (congrArg (fun r => r.2.1) v))
    (Prod.ext (fixed_row L {b} H (u := 3) (t := 1) ?_ (by decide) (congrArg (fun r => r.2.2.1) v))
      (fixed_row L Set.univ H (u := 1) (t := 1) ?_ (by decide) (congrArg (fun r => r.2.2.2) v))))
  · rw [full, none]
  · rw [full, first]
  · rw [full, second]
  · rw [full]

/-- Both examples without faces have the same class orders. Their
different coefficient dimensions change the frozen and parameter orders. -/
theorem no_faces_orders [IsEmpty K.F] {p₀ p₁ : ℕ}
    (h : four a b (fun T => Nat.card (L.H1 T H)) = (1, 3, 3, 3))
    (v : four a b (fun T => Nat.card (Values L T R)) = (p₀ * 3, p₁, p₁, 1)) :
    four a b (fun T => orders L T H) =
      ((p₀,3,1,p₀*3), (p₁,1,1,p₁), (p₁,1,1,p₁), (1,1,1,1)) := by
  have full : Nat.card (L.H1 Set.univ H) = 3 := congrArg (fun r => r.2.2.2) h
  have none : Nat.card (L.H1 ∅ H) = 1 := congrArg Prod.fst h
  have first : Nat.card (L.H1 {a} H) = 3 := congrArg (fun r => r.2.1) h
  have second : Nat.card (L.H1 {b} H) = 3 := congrArg (fun r => r.2.2.1) h
  refine Prod.ext (no_faces_row L ∅ H (u := 3) (t := p₀) ?_ (by decide) (congrArg Prod.fst v))
    (Prod.ext ?_ (Prod.ext ?_
      (no_faces_row L Set.univ H (u := 1) (t := 1) ?_ (by decide)
        (congrArg (fun r => r.2.2.2) v))))
  · rw [full, none]
  · have hq := no_faces_row L {a} H (u := 1) (t := p₁) (by rw [full, first]) (by decide)
      ((congrArg (fun r => r.2.1) v).trans (mul_one p₁).symm)
    simpa only [mul_one] using hq
  · have hq := no_faces_row L {b} H (u := 1) (t := p₁) (by rw [full, second]) (by decide)
      ((congrArg (fun r => r.2.2.1) v).trans (mul_one p₁).symm)
    simpa only [mul_one] using hq
  · rw [full]

end SHIGURE.Ariadne.Conservation
