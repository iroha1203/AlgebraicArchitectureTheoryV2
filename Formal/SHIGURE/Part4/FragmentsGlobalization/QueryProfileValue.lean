import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryProfile
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryGlobal

/-! # Finite support of the actual recovered quantity in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
variable {sig : Signature.{u}} {X : sig.SortType → Type u}

variable {I : Type v} {S : I → Set (Input (sig := sig) X)}
  (cov : ∀ k, ∃ i, k ∈ S i) (a : ∀ i, Sheet Answer (S i))
  (agree : ∀ i j k (p : k ∈ S i) (q : k ∈ S j), a i k p = a j k q)
  {Y : Type w} {J : Type t} (q : sig.Quantity)
  (arg : Y → J → Assignment X (sig.quantityArity q).inputs)
  (nz : X (sig.quantityArity q).output → Prop)

include agree in
/-- Coordinates can be queried by any indexed family of actual inputs.
The recovered quantity has finite support for each parameter exactly
when the observed active entries respect one finite profile per parameter. -/
theorem quantity_finite_iff :
    (∀ y, Set.Finite {j | nz ((realize cov a).quantity q (arg y j))}) ↔
      ∃ D : Y → Finset J, ∀ i y j (h : Input.quantity q (arg y j) ∈ S i),
        nz (a i _ h) → j ∈ D y := by
  constructor
  · intro z
    refine ⟨fun y => (z y).toFinset,fun i y j h b => (z y).mem_toFinset.mpr ?_⟩
    change nz (read (realize cov a) (.quantity q (arg y j)))
    rw [realize_at cov a agree i _ h]
    exact b
  · rintro ⟨D,k⟩ y
    apply (D y).finite_toSet.subset
    intro j h
    obtain ⟨i,b⟩ := cov (.quantity q (arg y j))
    apply k i y j b
    rw [← realize_at cov a agree i _ b]
    exact h

end SHIGURE.Queries
