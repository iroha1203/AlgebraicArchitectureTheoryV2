import Formal.SHIGURE.Part4.Ariadne.EffectiveData

/-! # Coordinate identities for the enumeration in Theorem 11.7, step 5

The two enumerations can exchange pairs before testing the equations.
The identities use the same linear map on both sides. Its section
property only enters when checking which pairs satisfy the equations.
-/

namespace SHIGURE.Ariadne.Effective
open Blocks
universe o u v w t
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {Y : Type w} {B : Type t}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y] [AddCommGroup B] [Module k B]
  (A : System k X Z Y B) (T : Y →ₗ[k] X)

/-- Theorem 11.7, step 5. Inverse lemma for the coordinate enumeration.
Both maps in (11.9) use the same lift of the public residual, so it
cancels for every linear map `T` and every pair of coordinates. -/
theorem encode_decode (p : Z × X) : encode A T (decode A T p) = p := by
  refine Prod.ext rfl ?_
  change T (A.r - A.F p.1) + p.2 - T (A.r - A.F p.1) = p.2
  rw [add_sub_cancel_left]

/-- Theorem 11.7, step 5. Inverse lemma for the primitive enumeration.
The public coordinate in (11.9) is unchanged, so reconstruction adds
back the term subtracted by `encode` for any choice of `T`. -/
theorem decode_encode (q : X × Z) : decode A T (encode A T q) = q := by
  refine Prod.ext ?_ rfl
  change T (A.r - A.F q.2) + (q.1 - T (A.r - A.F q.2)) = q.1
  rw [add_comm, sub_add_cancel]

/-- Theorem 11.7, step 5. Compatibility lemma for decoding the target
in (11.10). The block identity from step 1 and linearity of `T` give
the change of lift under each original vertex label `b`. -/
theorem decode_target (p : Z × X) (b : B) :
    decode A T (target A T p b) = translate A (decode A T p) b := by
  refine Prod.ext ?_ rfl
  change T (A.r - A.F (p.1 + A.c b)) + (p.2 + (A.a b - T (A.D (A.a b)))) =
    T (A.r - A.F p.1) + p.2 + A.a b
  rw [map_add A.F, sub_add_eq_sub_sub, eq_neg_of_add_eq_zero_right (A.chain b),
    sub_neg_eq_add, map_add T, add_add_add_comm, add_comm (T (A.D (A.a b))),
    sub_add_cancel]

/-- Theorem 11.7, step 5. Compatibility lemma for encoding a primitive
translation. The inverse identities (11.9) transport the block identity
used in `decode_target` to (11.10) with the same vertex label. -/
theorem encode_translate (q : X × Z) (b : B) :
    encode A T (translate A q b) = target A T (encode A T q) b := by
  have h := decode_target A T (encode A T q) b
  rw [decode_encode] at h
  rw [← h, encode_decode]

end SHIGURE.Ariadne.Effective
