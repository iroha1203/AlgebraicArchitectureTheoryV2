import Formal.SHIGURE.Part4.Ariadne.AssemblyRead
import Formal.SHIGURE.Part4.Ariadne.AssemblyFamily

/-! # Testing strict composition after recovery in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Assembly
open Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
variable (C : J → Chart k L H)

/-- Exactly the same forbidden entries vanish after recovery. -/
theorem Chart.allowed_iff (D : Chart k L H) (S : Set L.Candidate) (a : D.Obj) :
    D.Allowed S a ↔ ∀ (d : L.Candidate) (h : d.val ∈ D.U.edges), d ∉ S →
      (D.get.obj a).solve.h.val ⟨d.val, h⟩ = 0 := by
  unfold Chart.Allowed
  apply forall_congr'
  intro d
  apply forall_congr'
  intro h
  rw [D.get_candidate a ⟨d.val, h⟩ d.property]

/-- The shared entries agree precisely when the actual recovered corrections agree. -/
theorem agree_iff (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
    (a : ∀ i, (C i).Obj) :
    Agree C a ↔ ∀ i j (d : Edge V) (hi : d ∈ (C i).U.edges) (hj : d ∈ (C j).U.edges),
      ((C i).get.obj (a i)).solve.h.val ⟨d, hi⟩ =
        ((C j).get.obj (a j)).solve.h.val ⟨d, hj⟩ := by
  unfold Agree
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases h : j = i
  · subst j
    exact iff_of_true (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro hj
  rw [Chart.get_shared _ _ ⟨d, hi⟩ (outside i j h hj),
    Chart.get_shared _ _ ⟨d, hj⟩ (outside j i (Ne.symm h) hi)]

/-- All labels agree exactly when the actual vertical components agree. -/
theorem match_iff {S : Set L.Candidate} {a b : Glue C S}
    (f : ∀ i, a.point i ⟶ b.point i) :
    Match (a := a) (b := b) f ↔
      ∀ i j (x : V) (hi : x ∈ (C i).U.vertices) (hj : x ∈ (C j).U.vertices),
        ((C i).get.map (f i)).app ⟨x, hi⟩ = ((C j).get.map (f j)).app ⟨x, hj⟩ := by
  constructor
  · intro h i j x hi hj
    exact congrArg R.vertical (h i j x hi hj)
  · intro h i j x hi hj
    exact congrArg (fun t : Vertical p (X x) => (R.coordinates x).symm (Additive.ofMul t))
      (h i j x hi hj)

end SHIGURE.Ariadne.Assembly
