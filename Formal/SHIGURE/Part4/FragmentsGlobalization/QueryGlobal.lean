import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryMerge
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryDecode

/-! # Unique realization of all compatible records in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {X : sig.SortType → Type u}

variable {I : Type v} {S : I → Set (Input (sig := sig) X)}
  (cov : ∀ k, ∃ i, k ∈ S i)
  (a : ∀ i, Sheet Answer (S i))

/-- The realized structure has exactly the given fixed carriers. -/
def realize : Structure sig := decode (merge cov a)

/-- Every recorded entry holds for the realized structure. -/
theorem realize_at (agree : ∀ i j k (p : k ∈ S i) (q : k ∈ S j), a i k p = a j k q)
    (i : I) (k : Input (sig := sig) X) (p : k ∈ S i) :
    read (realize cov a) k = a i k p := by
  change read (decode (merge cov a)) k = _
  exact (congrFun (read_decode (merge cov a)) k).trans (merge_at cov a agree i k p)

/-- Any structure on the fixed carriers giving those answers is the
realized one. The explicit equality identifies the types of the tables. -/
theorem realize_unique (A : Structure sig) (e : A.carrier = X)
    (ha : ∀ i k (p : k ∈ S i), (e ▸ read A : Table (sig := sig) X) k = a i k p) :
    A = realize cov a := by
  subst X
  have eq : read A = merge cov a := by
    funext k
    exact ha _ k (cov k).choose_spec
  exact (decode_read A).symm.trans (congrArg decode eq)

end SHIGURE.Queries
