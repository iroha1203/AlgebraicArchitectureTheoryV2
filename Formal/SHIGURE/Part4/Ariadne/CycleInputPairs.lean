import Formal.SHIGURE.Part4.Ariadne.CycleInputOps

/-! # All actual shifts in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

variable (T : A ≃ₗ[F] A) (S : Set design.Candidate)
local notation "R" => ops T

/-- The complete table of operations has exactly two free entries
before the permission restrictions. -/
def pairRows : Rows (table ∘ R) cells (fun _ => 0) design S ≃ Pairs S where
  toFun r := ⟨(r.val e,r.val f), r.property.2.1 left, r.property.2.1 right⟩
  invFun a := ⟨values a.val.1 a.val.2, fun _ h => h.elim, by
    intro d
    rcases candidates d with rfl | rfl
    · exact a.property.1
    · exact a.property.2, funext fun i => i.elim⟩
  left_inv r := Subtype.ext (values_read _)
  right_inv _ := rfl

/-- The permitted pairs describe all actual repairs. -/
def pairs : Repairs T S ≃ Pairs S :=
  (repairRows R R cells (fun _ => 0) (aligned T) design S).trans (pairRows T S)

/-- Read the original affine operations at arbitrary arguments. -/
theorem pair_apply (a : Pairs S) (x : A) :
    (show A ≃ᵃ[F] A from ((pairs T S).symm a).op e) x = x + a.val.1 ∧
    (show A ≃ᵃ[F] A from ((pairs T S).symm a).op f) x = T x + a.val.2 :=
  ⟨row_restore R R cells (fun _ => 0) (aligned T) design S ((pairRows T S).symm a) e x,
   row_restore R R cells (fun _ => 0) (aligned T) design S ((pairRows T S).symm a) f x⟩

end SHIGURE.Ariadne.RoundTrip
