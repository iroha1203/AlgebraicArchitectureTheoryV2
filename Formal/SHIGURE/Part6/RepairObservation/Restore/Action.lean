import Formal.SHIGURE.Part4.Ariadne.FreezeFieldData
import Formal.SHIGURE.Part4.Ariadne.RepairRealize

/-! # Applying the computed correction to the supplied operations

Proposition 21.9(4). The same numerical answer can be used on different
reference operations. It does not in general give their corrected tables.

## Implementation notes

The actual projection kernel already consists of automorphisms. Compose
their underlying arrows in the original category. An equivalence on the
space of possible reference operations records the exact dependence on
the base. It follows without having to enumerate states or to assume that
the ambient category is concrete.
-/

namespace SHIGURE.Ariadne.Selection
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (R : Selection p q X)

/-- The action of one evaluated edge vector on arbitrary reference
operations. The inverse removes the same target automorphisms. -/
def actionOnBases (h : R.C1) : Operations X ≃ Operations X where
  toFun base e := base e ≫ R.act (h e)
  invFun out e := out e ≫ (R.iota (h e)).val.inv
  left_inv base := by
    funext e
    change (base e ≫ (R.iota (h e)).val.hom) ≫ (R.iota (h e)).val.inv = _
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv out := by
    funext e
    change (out e ≫ (R.iota (h e)).val.inv) ≫ (R.iota (h e)).val.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- In travel order the actual edge precedes the correction. -/
theorem actionOnBases_apply (h : R.C1) (base : Operations X) (e : Edge V) :
    R.actionOnBases h base e = base e ≫ arrow (R.iota (h e)) := rfl

/-- This computation agrees with the adjustment of Lemma 11.3 at the
given selection, including a base different from the one at the origin. -/
theorem actionOnBases_base (h : R.C1) (T : Selection p q X) :
    R.actionOnBases h T.base = T.adjusted h := rfl

/-- With one fixed numerical answer the corrected operations coincide if
and only if the base operations already coincided. -/
theorem actionOnBases_eq_iff (h : R.C1) (base base' : Operations X) :
    R.actionOnBases h base = R.actionOnBases h base' ↔ base = base' :=
  (R.actionOnBases h).injective.eq_iff

variable (L : Layout K) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (S : Set L.Candidate) {d : ℕ} (b : edges L (R := R) k S ≃ₗ[k] (Fin d → k))

/-- Decode the computed vector, then apply it to the supplied reference
operations. Neither step asks for an input parameter or a representative. -/
def applyCoordinates (x : Fin d → k) (base : Operations X) : Operations X :=
  R.actionOnBases (b.symm x).val base

local notation "applyTo" => R.applyCoordinates L k S b

/-- The decoder is evaluated exactly at the given coordinate vector. -/
theorem applyCoordinates_edge (x : Fin d → k) (base : Operations X) (e : Edge V) :
    applyTo x base e = base e ≫ R.act ((b.symm x).val e) := rfl

/-- The entire input-dependent reference family is necessary to
distinguish different tables obtained with the same correction. -/
theorem applyCoordinates_eq_iff (x : Fin d → k) (base base' : Operations X) :
    applyTo x base = applyTo x base' ↔ base = base' :=
  R.actionOnBases_eq_iff _ _ _

/-- A fixed edge has zero coordinate for every possible solver output. -/
theorem applyCoordinates_fixed (x : Fin d → k) (base : Operations X) (e : Edge V)
    (he : e ∈ L.P.edges) : applyTo x base e = base e := by
  have hz : (b.symm x).val e = 0 :=
    congrFun (show L.P.cut1 R (b.symm x).val = 0 from (b.symm x).property.1) ⟨e, he⟩
  rw [R.applyCoordinates_edge, hz, R.act_zero, Category.comp_id]

/-- No candidate outside the permitted set changes, even before
checking the face equation. -/
theorem applyCoordinates_forbidden (x : Fin d → k) (base : Operations X) (e : L.Candidate)
    (he : e ∉ S) : applyTo x base e.val = base e.val := by
  have hz := (b.symm x).property.2 e he
  rw [R.applyCoordinates_edge, hz, R.act_zero, Category.comp_id]

/-- With the base fixed, the actual operations distinguish every pair
of correction vectors by strong cancellation. -/
theorem applyCoordinates_injective (T : Selection p q X) :
    Function.Injective (fun x => applyTo x T.base) := by
  intro x y h
  apply b.symm.injective
  apply Subtype.ext
  funext e
  exact T.cancel_act (Strong.first (T.base_strong e) (T.base_projected e)) (congrFun h e)

end SHIGURE.Ariadne.Selection
