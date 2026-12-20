import Formal.SHIGURE.Part6.RepairObservation.Conservation.EndpointCost
import Formal.SHIGURE.Part4.Ariadne.FiberTowerResults

/-! # Actual target repairs under the comparison of Construction 11.20

## Implementation notes

The raised comparison works across different universes of morphisms.
The edge and vertex entries are those of the original solved repairs.
The strict obstruction uses Theorem 16.20 on that same comparison,
with the source repair recovered bijectively from its edge value.
The target reading is likewise bijective, so the optimal cost of
returning the full endpoint output is unchanged by the reading.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Target
open CategoryTheory Quiver Recovery ConstrainedChanges TowerMap HomologicalComplex
universe u v w t i j m n s r w' t' i' j' m' n'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}
  {T : Triple p q p' q' X Y} (L : Layout K) (S : Set L.Candidate)
  (h : Preserves T H H') (e : L.P.Fixed H) (e' : L.P.Fixed H') (k : Repair H' L S)

/-- Keep the original target isomorphism and the entire source repair value. -/
theorem actual_coordinates (a : EndpointFiber (h.repairs L S) k) :
    (coordinates (h.raisedReading L S e e') k a).val =
      (ULift.up (ULift.up a.iso.hom.translate.b), ULift.up (ULift.up a.fst.solve.h)) := by
  rw [coordinates_apply, h.raised_source L S e e']
  exact Prod.ext (((h.raisedReading L S e e').identification k a).symm.trans
    (h.target_label L S e e' k a)) rfl

/-- Reading the strict equation retains the given numerical correction exactly. -/
theorem actual_equality (a : Repair H L S) :
    (h.raised L S).f 1 (((h.raisedReading L S e e').source.obj a).value) =
      ((h.raisedReading L S e e').target.obj k).value ↔
        ((h.repairs L S).obj a).solve.h = k.solve.h := by
  rw [h.raised_source L S e e', h.target_value L S e e' k]
  change (h.raised L S).f 1 (ULift.up (ULift.up a.solve.h)) = ULift.up (ULift.up k.solve.h) ↔ _
  rw [← h.read_one L S a]
  exact ⟨fun e => congrArg (fun x => x.down.down) e,
    fun e => congrArg (fun x => ULift.up (ULift.up x)) e⟩

/-- In §21.9 strict output is precisely the vanishing of the Theorem 16.20
class for the actual prescribed numerical correction. -/
theorem actual_strict (z : H.Coherent) :
    strictClass (h.raised L S) (congrArg ULift.up (actual_closed L S e z))
      ((h.raisedReading L S e e').target.obj k) = 0 ↔
        ∃ a : Repair H L S, ((h.repairs L S).obj a).solve.h = k.solve.h := by
  rw [strict_zero_iff]
  let r := h.raisedReading L S e e'
  constructor
  · rintro ⟨a⟩
    obtain ⟨b, hb⟩ := r.bij.surjective ⟨a.val, a.property.1⟩
    refine ⟨b, (actual_equality L S h e e' k b).mp ?_⟩
    change (h.raised L S).f 1 (r.source.obj b).value = _
    rw [hb]
    exact a.property.2
  · rintro ⟨a, ha⟩
    exact ⟨⟨(r.source.obj a).value, (r.source.obj a).law,
      (actual_equality L S h e e' k a).mpr ha⟩⟩

include e e' in
/-- Theorem 11.22 yields an actual lift of every specified repair
and a unique compatible arrow between any two output witnesses. -/
theorem actual_transport (z : H.Coherent)
    (low : IsIso (homologyMap (h.raised L S) 0) ∧ IsIso (homologyMap (h.raised L S) 1) ∧
      Mono (homologyMap (h.raised L S) 2)) :
    Nonempty (EndpointFiber (h.repairs L S) k) ∧
      ∀ x y : EndpointFiber (h.repairs L S) k, ∃! _ : x ⟶ y, True :=
  (equivalence_iff (h.repairs L S)).mp (h.raised_equivalence L S e e' z low) k

section Reading

universe a
variable {M : CochainComplex Ab.{a} ℕ} {δ ε : M.X 2} {I : Type*}

/-- Identifying two names for the same defect preserves bijectivity
when all recorded edge values agree. -/
theorem bijective_of_value (f : I → Object M δ) (g : I → Object M ε) (d : δ = ε)
    (same : ∀ x, (f x).value = (g x).value) (b : Function.Bijective g) :
    Function.Bijective f := by
  subst ε
  have eq : f = g := funext fun x => Object.ext (same x)
  exact eq.symm ▸ b

end Reading

/-- Every specified repair is read exactly once, including across
different universes in the two towers. -/
theorem target_bijective :
    Function.Bijective (h.raisedReading L S e e').target.obj :=
  bijective_of_value _ (raisedRead L S e').obj (h.raised_defect L S e e')
    (h.target_value L S e e') (raised_read_bijective L S e')

open Query.Decision

/-- For an arbitrary observation menu on the promised inputs, passing to
the cochain coordinates of Theorem 11.21 leaves the optimum unchanged. -/
theorem actual_cost {U J : Type*} {A : J → Type*} (ask : ∀ j, U → A j)
    (b : U → Repair H' L S) :
    adaptiveCount ask (fun x => Valid (Recovery.compare (h.raised L S)
      (ULift.up (actualDefect L S e))) ((h.raisedReading L S e e').target.obj (b x))) =
    adaptiveCount ask (fun x => Valid (h.repairs L S) (b x)) :=
  read_count_eq _ (target_bijective L S h e e')

/-- The actual repair comparison identifies the optimal procedures
by converting only the terminal output of a rule. -/
theorem actual_optimal_iff {U J : Type*} {A : J → Type*} (ask : ∀ j, U → A j)
    (b : U → Repair H' L S) (rule : Rule A (Reply (h.repairs L S))) :
    let reading := h.raisedReading L S e e'
    let mapped := recode (readReply reading (target_bijective L S h e e')) rule
    let valid := fun x => Valid (Recovery.compare (h.raised L S) (ULift.up (actualDefect L S e)))
      (reading.target.obj (b x))
    (Correct ask valid mapped ∧ worstCount ask mapped = adaptiveCount ask valid) ↔
      (Correct ask (fun x => Valid (h.repairs L S) (b x)) rule ∧
        worstCount ask rule = adaptiveCount ask (fun x => Valid (h.repairs L S) (b x))) :=
  read_optimal_iff (b := b) (q := ask) (h.raisedReading L S e e')
    (target_bijective L S h e e') rule

end SHIGURE.Ariadne.Conservation.Target
