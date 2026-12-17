import Formal.SHIGURE.Part4.Ariadne.EffectiveArrows
import Formal.SHIGURE.Part4.Ariadne.FiberCoordinate

/-! # Pointwise agreement with the mathematical formulas of Theorem 11.7 -/

namespace SHIGURE.Ariadne.Effective
open Blocks
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B) [DecidableEq k]
  (cols : List X) (rows : List (Y →ₗ[k] k))
  (span : Submodule.span k {x | x ∈ cols} = ⊤)
  (sep : ∀ y y' : Y, (∀ a ∈ rows, a y = a y') → y = y')

/-- Theorem 11.7, step 5. When the input passes (11.9), the finite
algorithm applied to its two entries is the mathematical recovery. -/
theorem decode_pair (p : Fiber.Point A) :
    decode A (prepare A cols rows) (pair A p) =
      (Fiber.recov A (Eliminate.sectionMap A.D cols rows span sep) p).val := rfl

/-- Step 5. On a solution of the primitive equation, subtracting the
computed lift returns exactly the two coordinates of (11.9). -/
theorem encode_solution (q : Fiber.Solution A) :
    encode A (prepare A cols rows) q.val =
      pair A (Fiber.coord A (Eliminate.sectionMap A.D cols rows span sep) q) := rfl

/-- Theorem 11.7, step 5. The same section supplies the displacement of
every label in (11.10), without another call to elimination. -/
theorem target_pair (p : Fiber.Point A) (b : B) :
    target A (prepare A cols rows) (pair A p) b =
      pair A (Fiber.move A (Eliminate.sectionMap A.D cols rows span sep) p b) := rfl

open CategoryTheory
variable (xs : List (X →ₗ[k] k)) (zs : List (Z →ₗ[k] k))
  (sx : ∀ x x' : X, (∀ a ∈ xs, a x = a x') → x = x')
  (sz : ∀ z z' : Z, (∀ a ∈ zs, a z = a z') → z = z')

include sx sz in
/-- Step 5. The finite check on two actual objects accepts precisely
the labels of arrows between those objects. The separate rows for
both coordinate spaces come from the supplied bases. -/
theorem hom_iff (p q : Fiber.Object A (Eliminate.sectionMap A.D cols rows span sep)) (b : B) :
    reident A (prepare A cols rows) xs zs (pair A p.point) (pair A q.point) b = true ↔
      ∃ f : p ⟶ q, Fiber.label f = b := by
  rw [reident_iff A _ xs zs sx sz, target_pair A cols rows span sep,
    (pair_injective A).eq_iff]
  exact ⟨fun h => ⟨⟨b, h⟩, rfl⟩, fun ⟨f, hf⟩ => hf ▸ Fiber.target f⟩

end SHIGURE.Ariadne.Effective
