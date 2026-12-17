import Formal.SHIGURE.Part4.Ariadne.NetworkCountSigns

/-! # All four scopes after changing the linear part in Example 11.14

The two equations determine u and h from z and v. Each column projects
onto just the permitted coordinates, inserting zeroes in the other slots
before reconstructing the complete solution.
-/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)

/-- Reconstruct the two always allowed labels by the straight equations. -/
private def straightRow (S : Set design.Candidate) (z v : F)
    (hb : b ∉ S → z = 0) (hc : c ∉ S → v = 0) : Answers false x y S :=
  ⟨(x - z, 2 * (y - x - v), z, v), (straight x y S _ _ z v).mpr ⟨rfl, rfl, hb, hc⟩⟩

/-- The empty scope has a unique solution even for unequal inputs. -/
def straightNone : Answers false x y ∅ ≃ Unit where
  toFun _ := ()
  invFun _ := straightRow x y ∅ 0 0 (fun _ => rfl) (fun _ => rfl)
  left_inv q := by
    rcases q with ⟨⟨u,h,z,v⟩,hq⟩
    obtain ⟨rfl,rfl,hb,hc⟩ := (straight _ _ _ _ _ _ _).mp hq
    obtain rfl := hb (by simp)
    obtain rfl := hc (by simp)
    rfl
  right_inv _ := rfl

/-- With only b permitted, z is free and v vanishes. -/
def straightB : Answers false x y {b} ≃ F where
  toFun q := q.val.2.2.1
  invFun z := straightRow x y {b} z 0 (fun h => (h rfl).elim) (fun _ => rfl)
  left_inv q := by
    rcases q with ⟨⟨u,h,z,v⟩,hq⟩
    obtain ⟨rfl,rfl,_,hc⟩ := (straight _ _ _ _ _ _ _).mp hq
    obtain rfl := hc distinct.symm
    rfl
  right_inv _ := rfl

/-- With only c permitted, v is free and z vanishes. -/
def straightC : Answers false x y {c} ≃ F where
  toFun q := q.val.2.2.2
  invFun v := straightRow x y {c} 0 v (fun _ => rfl) (fun h => (h rfl).elim)
  left_inv q := by
    rcases q with ⟨⟨u,h,z,v⟩,hq⟩
    obtain ⟨rfl,rfl,hb,_⟩ := (straight _ _ _ _ _ _ _).mp hq
    obtain rfl := hb distinct
    rfl
  right_inv _ := rfl

/-- With both labels permitted, z and v vary independently. -/
def straightAll : Answers false x y Set.univ ≃ F × F where
  toFun q := q.val.2.2
  invFun p := straightRow x y Set.univ p.1 p.2
    (fun h => (h trivial).elim) (fun h => (h trivial).elim)
  left_inv q := by
    rcases q with ⟨⟨u,h,z,v⟩,hq⟩
    obtain ⟨rfl,rfl,_,_⟩ := (straight _ _ _ _ _ _ _).mp hq
    rfl
  right_inv _ := rfl

end SHIGURE.Ariadne.Network
