import Formal.SHIGURE.Part6.OverwritePareto.Network.Matrix
import Formal.SHIGURE.Part6.OverwritePareto.Network.Equation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Effective equations directly from finite primitive arrays

## Implementation notes

A unit of the square matrix ring supplies a forward and an inverse
matrix, without any search for an inverse. Every operation used to
generate the equations acts by the forward matrix. The compiled system
returns three arrays in the caller's orders and works over both integer
and field coefficients. Its correctness uses evaluation on all states.
-/

namespace SHIGURE.Ariadne.Overwrite
open Network
universe u w t r s
variable {R : Type u} [CommRing R] {ι τ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype τ]
  {V : Type w} [Quiver.{t} V] (W : Cells.{w,t,r,s} V)
  (M : Edge V → (Matrix ι ι R)ˣ) (t₀ : Edge V → ι → R) (T : Edge V → Matrix ι τ R)
  (c₀ : W.F → ι → R) (C : W.F → Matrix ι τ R)

/-- Build the affine network of Construction 21.27 from the original
invertible slopes, the edge arrays and the face arrays. -/
def ofMatrices : Primitives R (τ → R) (ι → R) W where
  M e := Matrix.toLin'OfInv (M e).inv_val (M e).val_inv
  t₀ := t₀
  T := LinearMap.pi fun e => (T e).mulVecLin
  c₀ := c₀
  C := LinearMap.pi fun f => (C f).mulVecLin

local notation "D" => ofMatrices W M t₀ T c₀ C

/-- Direct evaluation of the reference edge from its scalar arrays. -/
theorem ofMatrices_edge (e : Edge V) (v : τ → R) (x : ι → R) :
    (D).edge v e x = (M e).val.mulVec x + t₀ e + (T e).mulVec v :=
  (D).edge_apply v e x

/-- Evaluate the specified comparison directly on the state. -/
theorem ofMatrices_compare (f : W.F) (v : τ → R) (x : ι → R) :
    (D).compare v f x = c₀ f + (C f).mulVec v + x := rfl

variable [DecidableEq (Edge V)] (K : Finset (Edge V))

/-- The operation used to test (21.20) in original numerical coordinates. -/
def matrixEdge (a : ↥K → ι → R) (v : τ → R) (e : Edge V) (x : ι → R) : ι → R :=
  (M e).val.mulVec x + if h : e ∈ K then a ⟨e,h⟩ else t₀ e + (T e).mulVec v

/-- The generated network implements exactly the conditional choice (21.18). -/
theorem ofMatrices_overwrite (a : ↥K → ι → R) (v : τ → R) :
    (D).overwrite K a v = matrixEdge M t₀ T K a v := by
  funext e x
  by_cases h : e ∈ K
  · rw [(D).overwrite_mem K a v e h, matrixEdge, dif_pos h]
    rfl
  · rw [(D).overwrite_out K a v e h, matrixEdge, dif_neg h]
    rfl

/-- The law on the generated network is exactly the face comparison of the
supplied arrays, whether or not the linear parts agree. -/
theorem ofMatrices_laws_iff (a : ↥K → ι → R) (v : τ → R) :
    (D).Laws K a v ↔
      ∀ f x, c₀ f + (C f).mulVec v + run (matrixEdge M t₀ T K a v) (W.left f) x =
        run (matrixEdge M t₀ T K a v) (W.right f) x := by
  rw [← ofMatrices_overwrite W M t₀ T c₀ C K a v]
  exact Iff.rfl

variable {I J H : Type*} [DecidableEq J] [DecidableEq H]
  (c : J ≃ ↥K × ι) (p : H ≃ τ) (r : I ≃ W.F × ι)

/-- A numerical system in the order of (21.19), generated for any given
member of a scope's finite powerset. All entries are computable from the data. -/
def system : Matrix I J R × (I → R) × Matrix I H R :=
  ((D).matrixD K c r, (D).matrixBase K r, (D).matrixB K p r)

/-- The finite arrays used in Theorem 21.34 have exactly the physical
solutions of (21.18), at each original input, in the supplied orders. -/
theorem system_iff [Fintype J] [Fintype H]
    (align : ∀ f, linearPart (D).M (W.left f) = linearPart (D).M (W.right f))
    (a : ↥K → ι → R) (v : τ → R) :
    let g := matrixEdge M t₀ T K a v
    let E := system W M t₀ T c₀ C K c p r
    (∀ f x, c₀ f + (C f).mulVec v + run g (W.left f) x = run g (W.right f) x) ↔
      E.1.mulVec (blockOrder R c a) =
        E.2.1 + E.2.2.mulVec (LinearEquiv.funCongrLeft R R p v) := by
  have h := (D).matrix_equation_iff K c p r align (blockOrder R c a)
    (LinearEquiv.funCongrLeft R R p v)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    ofMatrices_laws_iff] at h
  exact h

section Entries
variable {R : Type*} [CommRing R] {J E ι : Type*} [DecidableEq J]

/-- A single ordered coordinate decodes to the same named coordinate. -/
theorem decode_single [DecidableEq E] (p : J ≃ E) (j : J) (a : R) :
    (LinearEquiv.funCongrLeft R R p).symm (Pi.single j a) = Pi.single (p j) a := by
  funext e
  change (Pi.single j a : J → R) (p.symm e) = _
  by_cases h : e = p j
  · subst e
    rw [p.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
  · have ne : p.symm e ≠ j := fun he => h (p.symm_apply_eq.mp he)
    rw [Pi.single_eq_of_ne ne, Pi.single_eq_of_ne h]

/-- For the scalar columns in (21.19), decoding puts the coefficient at
the edge and state coordinate named by the order. All other entries
vanish, and a zero coefficient gives the zero vector. -/
theorem blockOrder_single [DecidableEq E] [DecidableEq ι] (c : J ≃ E × ι)
    (j : J) (a : R) :
    (blockOrder R c).symm (Pi.single j a) =
      Pi.single (c j).1 (Pi.single (c j).2 a) := by
  change LinearEquiv.curry R R E ι ((LinearEquiv.funCongrLeft R R c).symm
    (Pi.single j a)) = _
  rw [decode_single]
  funext e d
  change (Pi.single (c j) a : E × ι → R) (e,d) = _
  by_cases he : e = (c j).1
  · subst e
    rw [Pi.single_eq_same]
    by_cases hd : d = (c j).2
    · subst d
      change (Pi.single (c j) a : E × ι → R) (c j) = _
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · have h : ((c j).1,d) ≠ c j := fun h => hd (congrArg Prod.snd h)
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hd]
  · have h : (e,d) ≠ c j := fun h => he (congrArg Prod.fst h)
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne he]
    rfl

end Entries

end SHIGURE.Ariadne.Overwrite

namespace SHIGURE.Ariadne.Network.Primitives
open Overwrite
universe u w t r s
variable {R : Type u} [CommRing R] {ι τ I J H : Type*}
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R (τ → R) (ι → R) W) (K : Finset (Edge V))
  [DecidableEq J] [DecidableEq H] (c : J ≃ ↥K × ι) (p : H ≃ τ) (r : I ≃ W.F × ι)

/-- Each numerical coefficient of the written values is the corresponding
entry of the suffix-product block from (21.19). -/
theorem matrixD_entry [DecidableEq ι] (i : I) (j : J) :
    D.matrixD K c r i j =
      D.H (r i).1 (c j).1.val (Pi.single (c j).2 1) (r i).2 := by
  refine (columns_apply (D.overwriteD K) (blockOrder R c) (blockOrder R r) i j).trans ?_
  rw [blockOrder_apply, blockOrder_single, D.overwriteD_single]

variable [Fintype (Edge V)]

/-- Numerical intercept of (21.19) in the supplied row order. -/
theorem matrixBase_entry (i : I) :
    D.matrixBase K r i = -D.c₀ (r i).1 (r i).2 -
      ∑ e ∈ Finset.univ.filter (fun e => e ∉ K), D.H (r i).1 e (D.t₀ e) (r i).2 := by
  rw [D.matrixBase_apply, D.overwriteBase_sum, Pi.sub_apply, Pi.neg_apply,
    Finset.sum_apply]

/-- Effective input entry of (21.19) at the given input basis column. -/
theorem matrixB_entry [DecidableEq τ] (i : I) (j : H) :
    D.matrixB K p r i j = -D.C (Pi.single (p j) 1) (r i).1 (r i).2 -
      ∑ e ∈ Finset.univ.filter (fun e => e ∉ K),
        D.H (r i).1 e (D.T (Pi.single (p j) 1) e) (r i).2 := by
  refine (columns_apply (D.overwriteB K) (LinearEquiv.funCongrLeft R R p)
    (blockOrder R r) i j).trans ?_
  rw [blockOrder_apply, decode_single, D.overwriteB_sum,
    Pi.sub_apply, Pi.neg_apply, Finset.sum_apply]

end SHIGURE.Ariadne.Network.Primitives
