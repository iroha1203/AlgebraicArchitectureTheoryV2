import Formal.SHIGURE.Part7.LocalReconstruction.GeometryClassFragments

/-! # Detecting a changed input of local composition (Example 22.2b)

## Implementation notes

Apply the support theorem to the class of an original comparison followed
by the identity class. If a specified output changes upon replacing the
comparison, every sufficient first fragment must notice the change. This
makes it possible to check a concrete failure without evaluating the
noncomputable choice of auxiliary presentation.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry.SignedQuery

open CategoryTheory

variable {L : Type u} {m : Mode} {glue diagrams : Bool}
  (P : TablePresentation (SignedRecord.{u,v} m glue diagrams L))
  {A B : SignedRecord.{u,v} m glue diagrams L}

local notation "Q" => SignedRecord.choices m glue diagrams L

/-- An original bit is recovered in every finite local table containing
its transferred address. -/
theorem read_entry (f : A ⟶ B) (q : At A B) (S)
    (h : pull (P.realize_read A) (P.realize_read B) q ∈ S) :
    localFragment P ((Q).classEquiv P A B f) S
      ⟨pull (P.realize_read A) (P.realize_read B) q, h⟩ ↔ answer f q :=
  onClass_read P f q

/-- A matching bit and a nonmatching bit of one comparison survive together
after reading the endpoints and erasing the auxiliary choices. -/
theorem onClass_pair (f : A ⟶ B) (q r : At A B) (h : answer f q ∧ ¬ answer f r) :
    let a := (Q).classEquiv P A B f
    let e := pull (P.realize_read A) (P.realize_read B)
    onClass P a (e q) ∧ ¬ onClass P a (e r) :=
  ⟨(onClass_read P f q).mpr h.1, fun hr => h.2 ((onClass_read P f r).mp hr)⟩

/-- A changed bit persists under composition with the identity. It forces
a difference on a finite input fragment sufficient for the output table.
The second fragment is shared because the second comparison is fixed. -/
theorem changed_bit (f g : A ⟶ B) (q : At A B) (hf : answer f q) (hg : ¬ answer g q) :
    let a := (Q).classEquiv P A B f
    let b := (Q).classEquiv P A B g
    let e := ((Q).tables P).identity (P.read B)
    let S := {pull (P.realize_read A) (P.realize_read B) q}
    ∃ D : Finset (At (P.realize (P.read A)) (P.realize (P.read B))),
      localFragment P a D ≠ localFragment P b D ∧
        ∀ c : ((Q).tables P).Arrows (P.read A) (P.read B),
          localFragment P a D = localFragment P c D →
          localFragment P (((Q).tables P).multiply a e) S =
            localFragment P (((Q).tables P).multiply c e) S := by
  intro a b e S
  obtain ⟨D, E, h⟩ := local_finite_support P a e S
  refine ⟨D, ?_, fun c hc => h c e hc rfl⟩
  intro he
  have k := h b e he rfl
  have unit (z : A ⟶ B) :
      ((Q).tables P).multiply ((Q).classEquiv P A B z) e = (Q).classEquiv P A B z := by
    change ((Q).tables P).multiply _ (((Q).tables P).identity (P.read B)) = _
    rw [← ChoiceTables.classEquiv_identity, ← ChoiceTables.classEquiv_comp, Category.comp_id]
  rw [unit f, unit g] at k
  have mem : pull (P.realize_read A) (P.realize_read B) q ∈ S := Finset.mem_singleton_self _
  exact hg ((read_entry P g q S mem).mp
    ((congrFun k ⟨_, mem⟩).mp ((read_entry P f q S mem).mpr hf)))

end SHIGURE.Reconstruction.Geometry.SignedQuery
