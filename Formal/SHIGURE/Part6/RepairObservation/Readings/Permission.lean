import Formal.SHIGURE.Part6.RepairObservation.Readings.Probes

/-! # Adding the final edge and giving the first input in Example 21.7

## Implementation notes

The second parameter remains free. In the original order of the edges,
the labels on b and c are zero and the given last coordinate, respectively.
The only change to the information problem in the last calculation is
the fiber, with the same menu and the same output relation.
-/

noncomputable section

namespace SHIGURE.Ariadne.Network.Readings
open Correction Module Query.Decision

/-- The system when only c among the two candidate edges is permitted. -/
def enlarged : Correction F (F × F) (F × F × F) (F × F) where
  D := (LinearMap.fst F F (F × F)).prod
    (LinearMap.fst F F (F × F) + (LinearMap.snd F F F).comp (LinearMap.snd F F (F × F)))
  B := LinearMap.id
  b := 0

/-- The second edge remains free and the last adds to the second component. -/
theorem enlarged_apply (u h w : F) : enlarged.D (u,h,w) = (u,u+w) := rfl

/-- The right hand side does not change. -/
theorem enlarged_rhs (v : F × F) : enlarged.rhs v = v := zero_add _

/-- The correction operator of this scope is surjective. -/
theorem enlarged_onto : Function.Surjective enlarged.D :=
  fun v => ⟨(v.1, 0, v.2 - v.1), Prod.ext rfl (add_sub_cancel _ _)⟩

/-- The output from the given difference query solves the original two equations. -/
theorem reply (v : F × F) :
    enlarged.Valid v (some (v.1, 0, query none v)) := by
  rw [Correction.valid_some, enlarged_rhs, enlarged_apply]
  exact Prod.ext rfl (add_sub_cancel _ _)

/-- Existence for every input, at the stated scope. -/
theorem all_inputs (v : F × F) : enlarged.Solvable v :=
  ⟨_, reply v⟩

/-- The allowed coordinates match the actual face tests and forbidden zeros. -/
theorem enlarged_valid (v : F × F) (a : F × F × F) :
    enlarged.Valid v (some a) ↔ Pass true v.1 v.2 {c} (a.1,a.2.1,0,a.2.2) := by
  rw [Correction.valid_some, enlarged_rhs]
  change (a.1, a.1 + a.2.2) = v ↔ _
  simp [Pass, Prod.ext_iff]

/-- A complete correspondence of the numerical solutions with physical repairs. -/
def enlarged_equiv (v : F × F) :
    {a // enlarged.Valid v (some a)} ≃ Repairs true v.1 v.2 {c} :=
  Equiv.trans
    { toFun := fun a => ⟨(a.val.1,a.val.2.1,0,a.val.2.2), (enlarged_valid _ _).mp a.property⟩
      invFun := fun q => ⟨(q.val.1,q.val.2.1,q.val.2.2.2), by
        rcases q with ⟨⟨u,h,z,w⟩,hp⟩
        obtain rfl := hp.1 (show b ∉ ({c} : Set design.Candidate) from distinct)
        exact (enlarged_valid _ _).mpr hp⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨u,h,z,w⟩,hp⟩
        obtain rfl := hp.1 (show b ∉ ({c} : Set design.Candidate) from distinct)
        rfl }
    (answers true v.1 v.2 {c}).symm

/-- The actual correction in all four slots, as an assignment to Example 11.14. -/
theorem concrete (x y : F) : Pass true x y {c} (x,0,0,y-x) :=
  (enlarged_valid (x,y) _).mp (reply (x,y))

/-- Decision costs nothing in the enlarged scope. -/
theorem enlarged_decision :
    adaptiveCount (ask Set.univ query) (fun v => enlarged.Decision v.val) = 0 := by
  rw [enlarged.decision_count query whole (x := ⟨0, trivial⟩) (all_inputs _)]
  have hs : covers query ⊤ enlarged.direction ∅ := by
    apply (covers_iff _ _ _ _).mpr
    intro v _ _
    exact (enlarged.direction_eq_zero v).mpr (enlarged_onto _)
  exact bot_unique (minCount_le hs)

/-- Numerical output still costs two in the enlarged scope. -/
theorem enlarged_numerical :
    adaptiveCount (ask Set.univ query) (fun v => enlarged.Valid v.val) = 2 := by
  rw [enlarged.numerical_count query whole (x := ⟨0, trivial⟩) (all_inputs _)]
  exact right_hand_side_count

/-- Known x leaves only the vertical direction hidden. -/
theorem known_kernel (v : F × F) :
    v ∈ (LinearMap.fst F F F).ker ↔ v.1 = 0 := Iff.rfl

/-- With x already known, the same numerical task costs exactly one. -/
theorem known_numerical (s : F) :
    adaptiveCount (ask {v | (LinearMap.fst F F F) v = s} query)
      (fun v => enlarged.Valid v.val) = 1 := by
  refine (enlarged.numerical_count query (known (LinearMap.fst F F F) s)
    (x := ⟨(s,0), rfl⟩) (all_inputs _)).trans ?_
  apply le_antisymm
  · have h : covers query (LinearMap.fst F F F).ker enlarged.B {some true} := by
      rw [covers_iff]
      intro v hv e
      exact Prod.ext hv (e (some true) (by simp))
    exact (minCount_le h).trans (by decide)
  · apply le_minCount
    intro t ht
    have hn : t.Nonempty := by
      by_contra h
      have hp := (covers_iff _ _ _ _).mp ht (0,1) rfl (fun j hj => (h ⟨j, hj⟩).elim)
      exact one_ne_zero (congrArg Prod.snd hp)
    exact_mod_cast Finset.card_pos.mpr hn

end SHIGURE.Ariadne.Network.Readings
