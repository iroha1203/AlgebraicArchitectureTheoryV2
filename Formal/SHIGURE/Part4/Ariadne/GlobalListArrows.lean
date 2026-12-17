import Formal.SHIGURE.Part4.Ariadne.GlobalListData
import Formal.SHIGURE.Part4.Ariadne.RepairEquivalence

/-! # Direct enumeration of global reidentifications in Theorem 11.7

## Implementation notes

Enumerate the relative vertex cochains themselves. Filtering their
differentials alone would identify distinct automorphisms. The two
endpoints already satisfy the same permissions, so their difference
supplies the support condition in (11.4).
-/

noncomputable section
namespace SHIGURE.Ariadne.GlobalList
open CategoryTheory Quiver Space
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {S : Set L.Candidate}
variable [DecidableEq k] [Fintype (G0 k L.P R)]
  (xs : List (G1 k L.P R →ₗ[k] k))
  (sx : ∀ x y : G1 k L.P R, (∀ f ∈ xs, f x = f y) → x = y)
  (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1), R.edgeRho d (r • a) = r • R.edgeRho d a)

/-- Theorem 11.7, step 5. Apply the direct arrow filter to the linear
transport and actual endpoint corrections. Finite bases over the
finite field supply the vertex enumeration and edge tests. -/
def labels (A B : Repair H L S) : Finset (G0 k L.P R) :=
  arrows xs (globalD0 k lin L.P) (· + ·)
    ⟨A.coord, A.admissible.1⟩ ⟨B.coord, B.admissible.1⟩

include sx in
/-- Theorem 11.7, step 5. Membership API for `labels`. The separating
rows of the edge basis detect precisely the original translation
equation from Theorem 11.5. -/
theorem mem_labels (A B : Repair H L S) (b : G0 k L.P R) :
    b ∈ labels xs lin A B ↔ B.coord = A.coord + R.d0 b.val := by
  simp only [labels, arrows, Finset.mem_filter, Finset.mem_univ, true_and,
    Effective.equal_iff xs sx]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Theorem 11.7, step 5. Recover every actual reidentification once.
The edge basis separates corrections, and admissibility at both
endpoints makes the resulting translation eligible for Theorem 11.5. -/
def arrowEquiv (A B : Repair H L S)
    (sx : ∀ x y : G1 k L.P R, (∀ f ∈ xs, f x = f y) → x = y) :
    ↥(labels xs lin A B) ≃ (A ⟶ B) where
  toFun b :=
    let h := (mem_labels xs sx lin A B b.val).mp b.property
    let hb := L.mem_C0_of_difference R b.val A.solve.h B.solve.h h
    (reidentEquiv A B).symm ⟨⟨b.val.val, hb⟩, Subtype.ext h⟩
  invFun f := ⟨⟨f.vertex, f.relative⟩, (mem_labels xs sx lin A B _).mpr f.difference⟩
  left_inv _ := rfl
  right_inv f := (reidentEquiv A B).symm_apply_apply f

/-- Theorem 11.7, step 5. Projection API for `arrowEquiv`. After the
finite basis test, recovery retains the entire input vertex cochain. -/
theorem arrowEquiv_vertex (A B : Repair H L S) (b : ↥(labels xs lin A B)) :
    (arrowEquiv xs lin A B sx b).vertex = b.val.val := rfl

/-- Theorem 11.7, step 5. Inverse projection API for `arrowEquiv`.
With the same separating rows, the enumerated entry for an actual
arrow records its vertical components at every vertex. -/
theorem arrowEquiv_symm_val (A B : Repair H L S) (f : A ⟶ B) :
    ((arrowEquiv xs lin A B sx).symm f).val.val = f.vertex := rfl

end SHIGURE.Ariadne.GlobalList
