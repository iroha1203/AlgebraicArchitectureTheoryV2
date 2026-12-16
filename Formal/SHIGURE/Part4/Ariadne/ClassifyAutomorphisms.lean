import Formal.SHIGURE.Part4.Ariadne.ClassifyGroups
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # Automorphisms and degree zero in Theorem 11.5

## Implementation notes

Keep the two kernels in (11.5) in their own cochain groups. Their
identification preserves the ambient vertex cochain. In particular,
the inverse only checks that the zero differential is allowed by
(11.4). Requiring zero at the ends of forbidden edges could discard
automorphisms. We use the categorical automorphism group of a repair
so that the map for an enlargement is the actual functor's `mapAut`.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate}
  {H : Frame K R}

namespace Layout
variable (L : Layout K) (R : Selection p q X) {S T : Set L.Candidate}

/-- Theorem 11.5 API. A relative vertex cocycle satisfies the inverse
image condition of (11.4) for every permission set. -/
theorem fixedH0_mem_C0 (S : Set L.Candidate) (b : L.fixedH0 R) :
    b.val.val ∈ L.C0 R S := by
  refine (L.mem_C0 R S _).mpr ⟨b.val.property, ?_⟩
  have h : R.d0 b.val.val = 0 :=
    congrArg Subtype.val (show L.P.rd0 R b.val = 0 from b.property)
  rw [h]
  exact (L.C1 R S).zero_mem

/-- The last identification in (11.5). Forgetting the permissions
and reinstating them preserve all vertex coordinates. -/
def h0EquivFixed (S : Set L.Candidate) : L.H0 R S ≃+ L.fixedH0 R where
  toFun b := ⟨⟨b.val.val, b.val.property.1⟩, by
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    have hb := congrArg Subtype.val (show L.d0 R S b.val = 0 from b.property)
    exact hb⟩
  invFun b := ⟨⟨b.val.val, L.fixedH0_mem_C0 R S b⟩, by
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    have hb := congrArg Subtype.val (show L.P.rd0 R b.val = 0 from b.property)
    exact hb⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Theorem 11.5. The inclusion on degree zero cocycles is invertible
because even the smaller scope admits every relative cocycle. -/
def incH0 (i : S ⊆ T) : L.H0 R S ≃+ L.H0 R T where
  toFun b := ⟨L.inc0 R i b.val, by
    change L.d0 R T (L.inc0 R i b.val) = 0
    rw [L.d0_inc0 R i, show L.d0 R S b.val = 0 from b.property, map_zero]⟩
  invFun b := (L.h0EquivFixed R S).symm (L.h0EquivFixed R T b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Theorem 11.5 API. The induced map on degree zero is the restriction
of the cochain map of (11.4). -/
theorem incH0_val (i : S ⊆ T) (b : L.H0 R S) :
    (L.incH0 R i b).val = L.inc0 R i b.val := rfl

/-- Theorem 11.5. Under the common relative identification, every
enlargement acts by the identity on degree zero. -/
theorem h0EquivFixed_incH0 (i : S ⊆ T) (b : L.H0 R S) :
    L.h0EquivFixed R T (L.incH0 R i b) = L.h0EquivFixed R S b := rfl

end Layout

namespace Repair
variable (A : Repair H L S)

/-- Theorem 11.5. A reidentification from a repair to itself gives
a vertex cocycle by cancellation in the translation equation.
Conversely every cocycle gives a square on each actual operation. -/
def autH0Equiv : Aut A ≃* Multiplicative (L.H0 R S) where
  toFun f := Multiplicative.ofAdd ⟨f.hom.translate.b, by
    change L.d0 R S f.hom.translate.b = 0
    exact add_left_cancel (f.hom.translate.target.symm.trans (add_zero A.solve.h).symm)⟩
  invFun b := (Groupoid.isoEquivHom A A).symm ((reidentEquiv A A).symm
    ⟨b.toAdd.val, by rw [show L.d0 R S b.toAdd.val = 0 from b.toAdd.property, add_zero]⟩)
  left_inv _ := Aut.ext (Reident.ext fun _ => rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Theorem 11.5 API. Reading the cocycle at a vertex recovers the
original vertical automorphism of Definition 11.4. -/
theorem autH0Equiv_app (f : Aut A) (x : V) :
    R.vertical ((A.autH0Equiv f).toAdd.val.val x) = f.hom.app x := rfl

/-- Theorem 11.5 API. Realizing a cocycle uses its given component
at every vertex, including endpoints of forbidden edges. -/
theorem autH0Equiv_symm_app (b : L.H0 R S) (x : V) :
    (A.autH0Equiv.symm (Multiplicative.ofAdd b)).hom.app x = R.vertical (b.val.val x) := rfl

/-- Theorem 11.5. Enlarging the permissions on actual repairs induces
the cochain inclusion on their automorphism groups. -/
theorem autH0Equiv_mapAut (i : S ⊆ T) (f : Aut A) :
    (((repairInclusion L H i).obj A).autH0Equiv
      ((repairInclusion L H i).mapAut A f)).toAdd =
        L.incH0 R i (A.autH0Equiv f).toAdd := rfl

end Repair
end SHIGURE.Ariadne
