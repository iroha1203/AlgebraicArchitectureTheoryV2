import Formal.SHIGURE.Part6.OverwritePareto.Network.MatrixData
import Formal.SHIGURE.Part6.OverwritePareto.Choice.Affine

/-! # Compiling all actual replacement sets for Theorem 21.34

## Implementation notes

The finite observation table may repeat an input or use a different
index type. Evaluation passes through the supplied parameter map.
Each candidate replacement set has its own column count and uses
the restriction of the same order of edge names. The face order is
shared across sets, including when there are no rows or no columns.
-/

namespace SHIGURE.Ariadne.Network.Primitives
open SHIGURE.Ariadne.Overwrite SHIGURE.Overwrite.Choice
universe u w t r s
variable {R : Type u} [CommRing R] {U B : Type*} [LinearOrder B] {l d m : ℕ}
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R (Fin l → R) (Fin d → R) W)
  (key : Edge V ↪ B) (rows : Fin m ≃ W.F × Fin d) (input : U → Fin l → R)
  (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))

/-- Generate the affine systems of Theorem 21.34(2) directly from
a primitive network, for use on every member of a scope's powerset. -/
def compiled : Equations U (Finset (Edge V)) R :=
  Equations.ofAffine (m := fun _ => m) (n := fun K => K.card * d)
    (fun K => D.matrixD K (scalarOrder key K d) rows)
    (fun K => D.matrixBase K rows)
    (fun K => D.matrixB K (Equiv.refl _) rows) input

/-- The left-hand matrix is independent of the table row. -/
theorem compiled_matrix (K : Finset (Edge V)) (x : U) :
    (D.compiled key rows input).matrix K x =
      D.matrixD K (scalarOrder key K d) rows := rfl

/-- The effective input term and the intercept have the prescribed signs. -/
theorem compiled_rhs (K : Finset (Edge V)) (x : U) :
    (D.compiled key rows input).rhs K x =
      D.matrixBase K rows + (D.matrixB K (Equiv.refl _) rows).mulVec (input x) := rfl

include align in
/-- Every ordered solution decodes to an actual overwrite on the named edges. -/
theorem compiled_law (K : Finset (Edge V)) (x : U) (v : Fin (K.card * d) → R) :
    (D.compiled key rows input).law K x v ↔
      D.Laws K ((blockOrder R (scalarOrder key K d)).symm v) (input x) :=
  (D.matrix_equation_iff K (scalarOrder key K d) (Equiv.refl _) rows align v (input x)).symm

include align in
/-- Conversely every physical overwrite satisfying the laws gives
a solution in the generated order, with no choice of representative. -/
theorem compiled_encoded (K : Finset (Edge V)) (x : U) (a : ↥K → Fin d → R) :
    (D.compiled key rows input).law K x (blockOrder R (scalarOrder key K d) a) ↔
      D.Laws K a (input x) := by
  rw [D.compiled_law key rows input align, LinearEquiv.symm_apply_apply]

end SHIGURE.Ariadne.Network.Primitives

namespace SHIGURE.Ariadne.Overwrite
open Network
universe u w t r s
variable {R : Type u} [CommRing R] {U B : Type*} [LinearOrder B] {l d m : ℕ}
  {V : Type w} [Quiver.{t} V] (W : Cells.{w,t,r,s} V) [DecidableEq (Edge V)]
  (M : Edge V → (Matrix (Fin d) (Fin d) R)ˣ) (t₀ : Edge V → Fin d → R)
  (T : Edge V → Matrix (Fin d) (Fin l) R) (c₀ : W.F → Fin d → R)
  (C : W.F → Matrix (Fin d) (Fin l) R)
  (key : Edge V ↪ B) (rows : Fin m ≃ W.F × Fin d) (input : U → Fin l → R)

local notation "D" => ofMatrices W M t₀ T c₀ C

/-- With primitive arrays supplied, the generated law is precisely
the original comparison at every face and at every starting state. -/
theorem compiled_arrays
    (align : ∀ f, linearPart (D).M (W.left f) = linearPart (D).M (W.right f))
    (K : Finset (Edge V)) (x : U) (a : ↥K → Fin d → R) :
    let g := matrixEdge M t₀ T K a (input x)
    ((D).compiled key rows input).law K x (blockOrder R (scalarOrder key K d) a) ↔
      ∀ f z, c₀ f + (C f).mulVec (input x) + run g (W.left f) z = run g (W.right f) z := by
  dsimp only
  rw [(D).compiled_encoded key rows input align]
  exact ofMatrices_laws_iff W M t₀ T c₀ C K a (input x)

end SHIGURE.Ariadne.Overwrite
