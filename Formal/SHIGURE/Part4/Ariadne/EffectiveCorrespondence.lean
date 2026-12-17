import Formal.SHIGURE.Part4.Ariadne.EffectiveRaw
import Formal.SHIGURE.Part4.Ariadne.EffectiveMatch

/-! # Correspondence of the two finite tests on objects and arrows in Theorem 11.7 -/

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

include span sep in
/-- Theorem 11.7, step 5. A tested pair gives a solution by decoding,
and conversely every pair whose decoding solves the equation passes
both tests. This uses only the data for the one elimination. -/
theorem valid_decode (p : Z × X) :
    valid A (prepare A cols rows) rows p = true ↔
      primitive A rows (decode A (prepare A cols rows) p) = true := by
  rw [valid_iff A rows sep cols span, primitive_iff A rows sep]
  constructor
  · intro hp
    let q : Fiber.Point A := (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
    change A.equation (decode A _ (pair A q)) = _
    rw [decode_pair A cols rows span sep]
    exact (Fiber.recov A (Eliminate.sectionMap A.D cols rows span sep) q).property
  · intro hp
    let q : Fiber.Solution A := ⟨_, hp⟩
    have eq := encode_solution A cols rows span sep q
    change encode A _ (decode A (prepare A cols rows) p) = _ at eq
    rw [encode_decode] at eq
    rw [eq]
    exact ⟨Subtype.property _, Subtype.property _⟩

include span sep in
/-- Original equations and the tests of (11.9) give the same answer
after the effective coordinate change of step 5. -/
theorem primitive_encode (p : X × Z) :
    primitive A rows p = true ↔ valid A (prepare A cols rows) rows
      (encode A (prepare A cols rows) p) = true := by
  rw [valid_decode A cols rows span sep, decode_encode]

variable (T : Y →ₗ[k] X)
  (xs : List (X →ₗ[k] k)) (zs : List (Z →ₗ[k] k))
  (sx : ∀ x x' : X, (∀ a ∈ xs, a x = a x') → x = x')
  (sz : ∀ z z' : Z, (∀ a ∈ zs, a z = a z') → z = z')

include sx sz in
/-- Step 5. For each vertex label, both finite support checks in
(11.10) agree with the direct test after recovery. This commutation
uses only linearity of the stored transformation and the chain law. -/
theorem reident_decode (p q : Z × X) (b : B) :
    reident A T xs zs p q b = true ↔
      arrow A xs zs (decode A T p) (decode A T q) b = true := by
  rw [reident_iff A T xs zs sx sz, arrow_iff A xs zs sx sz, ← decode_target]
  exact (Function.LeftInverse.injective (show Function.LeftInverse (encode A T)
    (decode A T) from encode_decode A T)).eq_iff.symm

end SHIGURE.Ariadne.Effective
