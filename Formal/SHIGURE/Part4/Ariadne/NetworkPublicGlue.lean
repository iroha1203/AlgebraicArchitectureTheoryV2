import Formal.SHIGURE.Part4.Ariadne.NetworkPublicRelations
import Formal.SHIGURE.Part4.Ariadne.NetworkPublicKernel

/-! # Retaining the kernel when assembling Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)
local notation "R" => ops true x y
local notation "T" => selection R R

/-- The entire internal kernel of V is the line with coordinate h. -/
def kernelLine : Fiber.internal (blocks x y true) ≃ₗ[F] F :=
  let e : Fiber.internal (blocks x y true) ≃ₗ[F] Hidden x y true :=
    { toFun := Subtype.val
      invFun := fun a => ⟨a, private_zero x y true a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.trans (hiddenLine x y)

/-- The parameter is the correction at the repeated reflection. -/
theorem kernel_line_apply (a : Fiber.internal (blocks x y true)) :
    kernelLine x y a = localValue x y a.val.val .a rfl := rfl

/-- The fixed part has no faces requiring a comparison. -/
theorem fixed_faces : ∀ i ∈ design.P.faces,
    faceDefect (table ∘ R) cells (fun _ => 0) i = 0 :=
  fun _ h => h.elim

/-- One chart per face, retaining all candidates and shared edges. -/
abbrev charts :=
  atlas R R cells (fun _ => 0) (aligned true x y) design finite_cells (fixed_faces x y) region

/-- The two local points consist of the actual public relations and
private kernels just computed, with their gluing and permission tests. -/
def joined (S : Set design.Candidate) :
    Assembly.Glue (charts x y) S ≃ Answers true x y S :=
  (generatedRows R R cells (fun _ => 0) (aligned true x y) design S finite_cells
    (fixed_faces x y) region regions_cover).trans (tableAnswers true x y S)

/-- Every actual repair is recovered exactly once, even at empty scope. -/
def recoverAll (S : Set design.Candidate) :
    Assembly.Glue (charts x y) S ≃ Repairs true x y S :=
  (joined x y S).trans (answers true x y S).symm

end SHIGURE.Ariadne.Network
