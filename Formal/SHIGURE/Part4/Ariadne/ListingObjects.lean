import Formal.SHIGURE.Part4.Ariadne.ListingData

/-! # Exact agreement of the two finite sets of local objects -/

namespace SHIGURE.Ariadne.Listing
open Blocks Effective
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B) [Fintype X] [Fintype Z] [DecidableEq k]
  (cols : List X) (rows : List (Y →ₗ[k] k))
  (span : Submodule.span k {x | x ∈ cols} = ⊤)
  (sep : ∀ y y' : Y, (∀ a ∈ rows, a y = a y') → y = y')

include sep in
/-- Theorem 11.7, step 5. A pair occurs in the direct enumeration
precisely when it satisfies the original block equation. -/
theorem mem_direct (q : X × Z) :
    q ∈ direct A rows ↔ A.equation q = A.r := by
  simp only [direct, Finset.mem_filter, Finset.mem_univ, true_and, primitive_iff A rows sep]

include span sep

/-- Theorem 11.7, step 5. The coordinate list is the entire product
of the public relation and the kernel, including the empty case. -/
theorem mem_reduced (p : Z × X) :
    p ∈ reduced A (prepare A cols rows) rows ↔
      p.1 ∈ Fiber.relation A ∧ p.2 ∈ Fiber.internal A := by
  simp only [reduced, Finset.mem_filter, Finset.mem_univ, true_and, valid_iff A rows sep cols span]

/-- Step 5. Encoding all direct solutions produces the coordinate
enumeration exactly, with the individual pairs identified. -/
theorem map_direct :
    let T := prepare A cols rows
    (direct A rows).map (swap A T).toEmbedding = reduced A T rows := by
  intro T
  ext p
  rw [Finset.mem_map_equiv]
  simp only [direct, reduced, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (valid_decode A cols rows span sep p).symm

/-- Step 5. Decoding gives exactly the original list of solutions.
The transformation is computed only once from the supplied bases. -/
theorem map_reduced :
    let T := prepare A cols rows
    (reduced A T rows).map (swap A T).symm.toEmbedding = direct A rows := by
  intro T
  ext p
  rw [Finset.mem_map_equiv]
  simp only [direct, reduced, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (primitive_encode A cols rows span sep p).symm

end SHIGURE.Ariadne.Listing
