import Formal.SHIGURE.Part6.RepairObservation.Conservation.Procedures
import Mathlib.Logic.Equiv.Option

/-! # Cost preservation for complete target recovery in §21.9

## Implementation notes

The comparisons of the two menus may be different in each direction.
The proof uses two inequalities on the true adaptive optima, including
the infinite value when there is no correct rule. The specialization to
the reading of Theorem 11.21 transports the original repair witnesses.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Target
open CategoryTheory ConstrainedChanges
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {P : A ⥤ B} {Q : C ⥤ D} (s : A ⥤ C) (t : B ⥤ D) (e : s ⋙ Q ≅ P ⋙ t)
open Query.Decision
variable {U U' J J' : Type*} {Y : J → Type*} {Y' : J' → Type*}
  {q : ∀ j, U → Y j} {q' : ∀ j, U' → Y' j}
  {b : U → B} {b' : U' → D} (u : U' → U) (i : J → J') (decode : ∀ j, Y' (i j) → Y j)
  (answers : ∀ j x', decode j (q' (i j) x') = q j (u x'))
  (target : ∀ x', t.obj (b (u x')) = b' x')

include e answers target in
/-- When comparisons are available in both directions, the optimal
worst-case query counts agree for the complete endpoint output. -/
theorem count_eq [s.EssSurj] [t.Full] [t.Faithful]
    (s' : C ⥤ A) (t' : D ⥤ B) (e' : s' ⋙ P ≅ Q ⋙ t')
    [s'.EssSurj] [t'.Full] [t'.Faithful]
    (u' : U → U') (i' : J' → J) (decode' : ∀ j, Y (i' j) → Y' j)
    (answers' : ∀ j x, decode' j (q (i' j) x) = q' j (u' x))
    (target' : ∀ x, t'.obj (b' (u' x)) = b x) :
    adaptiveCount q (fun x => Valid P (b x)) =
      adaptiveCount q' (fun x => Valid Q (b' x)) :=
  le_antisymm (count_le s' t' e' u' i' decode' answers' target')
    (count_le s t e u i decode answers target)

open Recovery
universe w
variable {M N : CochainComplex Ab.{w} ℕ} {δ : M.X 2} {F : M ⟶ N}
  (r : Reading P F δ)

include answers in
/-- In particular the cochain comparison of Theorem 11.21 transports
a procedure for the original family when it preserves the readings. -/
theorem read_count_le :
    adaptiveCount q' (fun x => Valid (Recovery.compare F δ) (r.target.obj (b (u x)))) ≤
      adaptiveCount q (fun x => Valid P (b x)) := by
  letI := r.left
  letI := r.right.full
  letI := r.right.faithful
  exact count_le r.source r.target (eqToIso r.comm.symm) u i decode answers (fun _ => rfl)

variable (hb : Function.Bijective r.target.obj)

/-- A bijective reading of the target gives a bijection on all replies,
including failure, by the object bijections of Theorem 11.21. -/
def readReply : Reply P ≃ Reply (Recovery.compare F δ) :=
  Equiv.optionCongr (Equiv.sigmaCongr
    (β₁ := EndpointFiber P) (β₂ := EndpointFiber (Recovery.compare F δ))
    (Equiv.ofBijective _ hb) (fun k => Equiv.ofBijective _ (r.bijective k)))

/-- The bijection transports the specified isomorphism along the same square. -/
theorem readReply_apply (z : Reply P) :
    readReply r hb z = send r.source r.target (eqToIso r.comm.symm) z := by
  cases z <;> rfl

/-- A bijective target reading also reflects the requested target exactly. -/
theorem readReply_valid (k : B) (z : Reply P) :
    Valid P k z ↔ Valid (Recovery.compare F δ) (r.target.obj k) (readReply r hb z) := by
  cases z with
  | some a => exact hb.injective.eq_iff.symm
  | none =>
    exact not_nonempty_iff.symm.trans
      ((Equiv.ofBijective _ (r.bijective k)).nonempty_congr.not.trans not_nonempty_iff)

include hb in
/-- When the targets are read bijectively, the numerical input and
query menu may be held fixed while the entire output is reexpressed. -/
theorem read_count_eq :
    adaptiveCount q (fun x => Valid (Recovery.compare F δ) (r.target.obj (b x))) =
      adaptiveCount q (fun x => Valid P (b x)) := by
  classical
  apply le_antisymm
  · exact read_count_le (b := b) id id (fun _ => id) (fun _ _ => rfl) r
  · apply adaptiveCount_le_of_translation id id (fun _ => id) (readReply r hb).symm
      (fun _ _ => rfl)
    intro x z h
    apply (readReply_valid r hb (b x) _).mpr
    rwa [Equiv.apply_symm_apply]

end SHIGURE.Ariadne.Conservation.Target
