import Formal.SHIGURE.Part6.RepairObservation.Specialization.Law
import Formal.SHIGURE.Part6.RepairObservation.Regular.Restore

/-! # One allowed evaluation and the concrete outputs of Example 21.14

## Implementation notes

Use one known scalar multiple of the evaluation of the specified
comparison. The output predicates refer to the selected-coordinate
equation of the regular family. Its entire scalar solution set is
identified with the actual repairs at every field-valued point.
-/

noncomputable section
namespace SHIGURE.Ariadne.Specialization
open Matrix Network Regular
variable {k U : Type*} [Field k] [CommRing U] (φ : Base k →+* U)

/-- The single allowed response is obtained from the primitive operations. -/
def reply (j : Unit) (v : U) : U :=
  ((family k).change φ).network.read (fun _ => v) (((family k).change φ).probe j)

/-- The known multiple of the reading is exactly t v. -/
theorem reply_eq (j : Unit) (v : U) : reply φ j v = φ (parameter k) * v := by
  rw [reply, Primitives.read_eq]
  change φ (parameter k) * castRow φ (LinearMap.proj ())
    ((((1 : Matrix Unit Unit (Base k)).map φ) *ᵥ fun _ => v)) = _
  simp [castRow, mulVec, dotProduct]

/-- The row is the multiple of the actual comparison at zero, without
any evaluation of the structural parameter as a separate question. -/
theorem reply_comparison (v : U) :
    reply φ () v = φ (parameter k) *
      ((family k).change φ).network.compare (fun _ => v) () 0 () := by
  rw [reply_eq, comparison, Pi.zero_apply, zero_add]

/-- The generated repair equation at the correction whose unique entry is h. -/
def Fits (v h : U) : Prop :=
  let E := ((family k).equations layout Set.univ).map φ
  E.D *ᵥ (fun _ => h) = E.b + E.B *ᵥ (fun _ => v)

/-- The signed convention of (21.9) gives exactly t h = v. -/
theorem fits_iff (v h : U) : Fits φ v h ↔ φ (parameter k) * h = v :=
  equation_iff φ (fun _ => v) (fun _ => h)

/-- Correct Boolean decision of solvability. -/
def Decides (v : U) (z : Bool) : Prop := z = true ↔ ∃ h, Fits φ v h

/-- Correct numerical output, with failure reserved for impossible inputs. -/
def Corrects (v : U) : Option U → Prop
  | some h => Fits φ v h
  | none => ¬∃ h, Fits φ v h

variable {F : Type*} [Field F] (ψ : Base k →+* F)

/-- The actual repair set at the input, with no extra operations supplied. -/
abbrev Repairs (v : F) :=
  let D := ((family k).change ψ).network
  Repair (D.actual (D.ref 0) (aligned ψ) (fun _ => v)) layout Set.univ

/-- The scalar answer accounts for every repair and recovers it uniquely. -/
def repairEquiv (v : F) : {h : F // Fits ψ v h} ≃ Repairs ψ v := by
  let D := (family k).change ψ
  apply Equiv.trans _ (D.repairs layout Set.univ (D.network.ref 0) (fun _ => v) (aligned ψ))
  refine {
    toFun := fun h => ⟨fun _ => h.val, ?_⟩
    invFun := fun x => ⟨x.val column, ?_⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun x => Subtype.ext (funext fun c => congrArg x.val (column_unique c).symm) }
  · dsimp only [D]
    rw [Data.equations_map]
    exact h.property
  · rcases x with ⟨x,hx⟩
    dsimp only [D] at hx
    rw [Data.equations_map] at hx
    exact (fits_iff ψ _ _).mpr ((equation_iff ψ (fun _ => v) x).mp hx)

/-- The decision predicate therefore asks for an actual repair. -/
theorem decides_iff (v : F) (z : Bool) :
    Decides ψ v z ↔ (z = true ↔ Nonempty (Repairs ψ v)) := by
  rw [Decides, ← (repairEquiv ψ v).nonempty_congr, nonempty_subtype]

end SHIGURE.Ariadne.Specialization
