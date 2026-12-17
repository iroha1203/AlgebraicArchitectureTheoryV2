import Formal.SHIGURE.Part4.Ariadne.StrictListLocal
import Formal.SHIGURE.Part4.Ariadne.StrictListHom
import Formal.SHIGURE.Part4.Ariadne.ListingBasis
import Formal.SHIGURE.Part4.Ariadne.EliminateBasis

/-! # Finite basis inputs for the constituent groupoids in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.StrictList
open Blocks Effective
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B) (s : Blocks.Section A.D) [DecidableEq k]
open Module CategoryTheory
variable [Fintype k] {nx nz ny nb : ℕ}
  (b : Basis (Fin nx) k X) (c : Basis (Fin ny) k Y)
  (d : Basis (Fin nz) k Z) (v : Basis (Fin nb) k B)

/-- Step 5. The two support bases supply the complete list of pairs.
The internal columns and face rows certify the reduced test. -/
def basisObjects : Fintype (Fiber.Object A s) := by
  letI := Listing.ofBasis b
  letI := Listing.ofBasis d
  exact localObjects A s (List.ofFn b) (List.ofFn c.coord)
    (Eliminate.spans b) (Eliminate.separates c)

/-- Step 5. Compute the section extension using the internal basis,
then compare in the support bases for every vertex vector. -/
def basisArrows (p q : Fiber.Object A s) : Fintype (p ⟶ q) := by
  letI := Listing.ofBasis v
  let f := prepare A (List.ofFn b) (List.ofFn c.coord)
  exact localArrows A s (Replan.extend A.D s f)
    (List.ofFn b.coord) (List.ofFn d.coord) p q
    (Replan.computed A.D s (List.ofFn b) (List.ofFn c.coord)
      (Eliminate.spans b) (Eliminate.separates c))
    (Eliminate.separates b) (Eliminate.separates d)

end SHIGURE.Ariadne.StrictList
