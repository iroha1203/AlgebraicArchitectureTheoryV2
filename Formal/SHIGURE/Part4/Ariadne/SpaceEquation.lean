import Formal.SHIGURE.Part4.Ariadne.SpaceLocal
import Formal.SHIGURE.Part4.Ariadne.LocalArrowEquivalence

/-! # The affine equation before eliminating private corrections in Theorem 11.7

## Implementation notes

Keep the full fiber of the differential, including an empty fiber.
The correspondence transports a given correction and the actual
label of each vertex comparison, without picking a base solution.
-/

noncomputable section
namespace SHIGURE.Ariadne.Space
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R}
  {x y z : V} (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- The signed right hand side in (11.9). -/
def target (P U : Closed K) (H : Frame K R) (e : P.Fixed H) : C2 k P U R :=
  -LocalKernel.defect P U H e

/-- Identify actual local solutions with the entire affine fiber. -/
def solutions (P U : Closed K) (H : Frame K R) (e : P.Fixed H) :
    LocalSolution H P U ≃ {h : C1 k P U R // d1 k lin P U h = target k P U H e} where
  toFun a := ⟨a.h, a.relative e⟩
  invFun h := ⟨h.val, congrArg Subtype.val h.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence retains the original edge correction. -/
theorem solutions_apply (a : LocalSolution H P U) (e : P.Fixed H) :
    (solutions k lin P U H e a).val = a.h := rfl

/-- Every translation of (11.10) acts by the relative linear differential. -/
theorem move (a : LocalSolution H P U) (e : P.Fixed H) (b : C0 k P U R) :
    (solutions k lin P U H e (a.translate b)).val =
      (solutions k lin P U H e a).val + d0 k lin P U b := rfl

/-- The correction read from a repair belongs to the same vector space,
independently of whether the fixed faces have been checked globally. -/
def correction (A : LocalRepair H P U) : C1 k P U R := A.solve.h

/-- The linear coordinates leave every retained edge label unchanged. -/
theorem correction_val (A : LocalRepair H P U) :
    (correction k A).val = A.solve.h.val := rfl

/-- Given two actual repairs, retain all labels solving the linear action equation. -/
def comparisons (A B : LocalRepair H P U) :
    (A ⟶ B) ≃ {b : C0 k P U R // correction k B =
      correction k A + d0 k lin P U b} :=
  (localReidentEquiv A B).trans {
    toFun f := ⟨f.value, f.target⟩
    invFun v := ⟨v.val, v.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

/-- The coordinate is the original comparison at every retained vertex. -/
theorem comparisons_apply {A B : LocalRepair H P U} (f : A ⟶ B) :
    (comparisons k lin A B f).val = f.vertex := rfl

end SHIGURE.Ariadne.Space
