import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryImage

/-! # Combining all images of states in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {A B : Structure sig}
variable {I : Type v} {S : I → Set (State A)}
  (cov : ∀ k, ∃ i, k ∈ S i) (g : ∀ i, Images B (S i))
  (agree : ∀ i j k (p : k ∈ S i) (q : k ∈ S j), g i k p = g j k q)

/-- Read the map on each sort without choosing a value for an
unobserved state. -/
def joined (s : sig.SortType) (x : A.carrier s) : B.carrier s :=
  merge cov g ⟨s,x⟩

include agree

/-- The joined map takes the observed value. -/
theorem joined_value {i : I} {s : sig.SortType} {x : A.carrier s} {y : B.carrier s}
    (h : showsValue (g i) x y) : joined cov g s x = y := by
  obtain ⟨p,e⟩ := h
  exact (merge_at cov g agree i ⟨s,x⟩ p).trans e

/-- Every coordinate of an observed tuple is read by the same joined map. -/
theorem joined_tuple {i : I} {Γ : List sig.SortType}
    {x : Assignment A.carrier Γ} {y : Assignment B.carrier Γ}
    (h : showsTuple (g i) x y) : x.map (joined cov g) = y := by
  apply Assignment.ext
  intro s j
  exact joined_value cov g agree (i := i) (s := s) (x := x j) (h s j)

end SHIGURE.Queries
