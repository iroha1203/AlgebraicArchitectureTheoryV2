import Formal.SHIGURE.Part6.RepairObservation.Conservation.Procedures
import Formal.SHIGURE.Part6.RepairObservation.Linear.OptimalTransfer
import Formal.SHIGURE.Part6.RepairObservation.Linear.Recode

/-! # Cost preservation for complete target recovery in §21.9

## Implementation notes

The comparisons of the two menus may be different in each direction.
Two inequalities on the adaptive optima handle even the infinite
value when there is no correct rule. For the reading of Theorem 11.21
at a fixed menu, the output equivalence acts directly on each final
instruction and leaves the history unchanged.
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

include answers target in
/-- The two comparisons transport any given optimal procedure to a
correct optimal procedure, with the prescribed target isomorphism.
The reverse transfer follows by interchanging the comparisons. -/
theorem optimal_transfer [DecidableEq J] [DecidableEq J'] [s.EssSurj] [t.Full] [t.Faithful]
    (s' : C ⥤ A) (t' : D ⥤ B) (e' : s' ⋙ P ≅ Q ⋙ t')
    [s'.EssSurj] [t'.Full] [t'.Faithful]
    (u' : U → U') (i' : J' → J) (decode' : ∀ j', Y (i' j') → Y' j')
    (answers' : ∀ j' x, decode' j' (q (i' j') x) = q' j' (u' x))
    (target' : ∀ x, t'.obj (b' (u' x)) = b x) {r : Rule Y (Reply P)}
    (ok : Correct q (fun x => Valid P (b x)) r)
    (best : worstCount q r = adaptiveCount q (fun x => Valid P (b x))) :
    Correct q' (fun x => Valid Q (b' x)) (translateRule i decode (send s t e) r) ∧
      worstCount q' (translateRule i decode (send s t e) r) =
        adaptiveCount q' (fun x => Valid Q (b' x)) :=
  translate_optimal u i decode (send s t e) answers
    (transport_answer s t e u target) u' i' decode' (send s' t' e') answers'
    (transport_answer s' t' e' u' target') ok best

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
      adaptiveCount q (fun x => Valid P (b x)) :=
  adaptive_eq_of_recode (readReply r hb) (fun x => readReply_valid r hb (b x))
    (fun js => (js.length : ℕ∞))

/-- The fiber comparison preserves and reflects runs at every history
and undoing the reading restores the entire original rule. -/
theorem read_rule (rule : Rule Y (Reply P)) :
    recode (readReply r hb).symm (recode (readReply r hb) rule) = rule ∧
      ∀ (x : U) h js z, Runs q (recode (readReply r hb) rule) x h js (readReply r hb z) ↔
        Runs q rule x h js z :=
  ⟨recode_symm _ _,fun _ _ _ _ => runs_recode_equiv_iff _ _⟩

/-- The comparison of endpoint fibers identifies individual correct
and optimal procedures in both directions. -/
theorem read_optimal_iff (rule : Rule Y (Reply P)) :
    let mapped := recode (readReply r hb) rule
    let valid := fun x => Valid (Recovery.compare F δ) (r.target.obj (b x))
    (Correct q valid mapped ∧ worstCount q mapped = adaptiveCount q valid) ↔
      (Correct q (fun x => Valid P (b x)) rule ∧
        worstCount q rule = adaptiveCount q (fun x => Valid P (b x))) := by
  dsimp only
  rw [correct_recode_iff _ (fun x => readReply_valid r hb (b x)),
    worstCount_recode, read_count_eq r hb]

end SHIGURE.Ariadne.Conservation.Target
