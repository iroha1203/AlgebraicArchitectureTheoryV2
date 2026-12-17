import Formal.SHIGURE.Part4.Ariadne.EliminateBasis
import Formal.SHIGURE.Part4.Ariadne.EliminateImage
import Formal.SHIGURE.Part4.Ariadne.AssemblyData

/-! # The elimination on an actual internal differential in Theorem 11.7

## Implementation notes

Supply the two finite bases as inputs, without choosing a basis from
finite dimensionality in the algorithm. The mathematical chart also
includes the original frame and an arbitrary ambient groupoid. Only the
linear data on the supports enter the elimination.
-/

noncomputable section
namespace SHIGURE.Ariadne.Eliminate
open CategoryTheory Quiver Module Blocks Assembly
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (k : Type o) [Field k] [DecidableEq k] [∀ x, Module k (R.A x)]
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (L : Layout K) (O : Set (Edge V)) (U : Closed K) (H : Frame K R) (e : L.P.Fixed H)
  {d f : ℕ} (b : Basis (Fin d) k (Partition.Private k L O U R))
  (c : Basis (Fin f) k (Space.C2 k L.P U R))

/-- Theorem 11.7, step 5. Use the section computed from the private and
face bases in an actual chart, independently of permissions. -/
def chart : Chart k L H :=
  ⟨U, O, lin, e, fromBases (k := k) (X := Partition.Private k L O U R)
    (Y := Space.C2 k L.P U R) (actual k lin L O U H e).D b c⟩

/-- Theorem 11.7, step 5. Finite row tests on the residual of the actual
block equation recognize precisely the public relation of step 1. -/
theorem public_iff (z : Partition.Public k L O U R) :
    let A := actual k lin L O U H e
    inImage (k := k) (X := Partition.Private k L O U R) (Y := Space.C2 k L.P U R)
      A.D (List.ofFn b) (List.ofFn c.coord) (A.r - A.F z) = true ↔
      z ∈ Fiber.relation A := by
  intro A
  exact (inImage_iff (k := k) (X := Partition.Private k L O U R)
    (Y := Space.C2 k L.P U R) A.D _ _ (spans (k := k) b) (separates (k := k) c) _).trans
      (Fiber.mem_iff A z).symm

end SHIGURE.Ariadne.Eliminate
