import Formal.SHIGURE.Part4.Ariadne.NetworkCountSigns

/-! # All four original columns in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)

/-- Without permission the two fixed inputs must coincide. -/
theorem none_input (q : Answers true x y ∅) : y - x = 0 := by
  rcases q with ⟨⟨u,h,z,v⟩,hq⟩
  obtain ⟨_,eq,hb,hc⟩ := (reflected _ _ _ _ _ _ _).mp hq
  rw [hb (by simp), hc (by simp), sub_zero] at eq
  exact eq.symm

/-- For coinciding inputs h alone is free. -/
def reflectedNone (eq : y - x = 0) : Answers true x y ∅ ≃ F where
  toFun q := q.val.2.1
  invFun h := ⟨(x,h,0,0), (reflected _ _ _ _ _ _ _).mpr
    ⟨(sub_zero x).symm, by rw [eq,sub_zero], fun _ => rfl, fun _ => rfl⟩⟩
  left_inv q := by
    rcases q with ⟨⟨u,h,z,v⟩,hq⟩
    obtain ⟨hu,_,hb,hc⟩ := (reflected _ _ _ _ _ _ _).mp hq
    obtain rfl := hb (by simp)
    obtain rfl := hc (by simp)
    rw [sub_zero] at hu
    subst u
    rfl
  right_inv _ := rfl

/-- With b alone the shared label equals the difference of inputs. -/
def reflectedB : Answers true x y {b} ≃ F where
  toFun q := q.val.2.1
  invFun h := ⟨(x - (y-x),h,y-x,0), (reflected _ _ _ _ _ _ _).mpr
    ⟨rfl, (sub_self _).symm, fun a => (a rfl).elim, fun _ => rfl⟩⟩
  left_inv q := by
    rcases q with ⟨⟨u,h,z,v⟩,hq⟩
    obtain ⟨rfl,hv,_,hc⟩ := (reflected _ _ _ _ _ _ _).mp hq
    obtain rfl := hc distinct.symm
    have hz := sub_eq_zero.mp hv.symm
    subst z
    rfl
  right_inv _ := rfl

/-- With c alone the internal candidate supplies the difference. -/
def reflectedC : Answers true x y {c} ≃ F where
  toFun q := q.val.2.1
  invFun h := ⟨(x,h,0,y-x), (reflected _ _ _ _ _ _ _).mpr
    ⟨(sub_zero _).symm, (sub_zero _).symm, fun _ => rfl, fun a => (a rfl).elim⟩⟩
  left_inv q := by
    rcases q with ⟨⟨u,h,z,v⟩,hq⟩
    obtain ⟨rfl,rfl,hb,_⟩ := (reflected _ _ _ _ _ _ _).mp hq
    obtain rfl := hb distinct
    simp only [sub_zero]
  right_inv _ := rfl

/-- The full column retains h and z independently. -/
def reflectedAll : Answers true x y Set.univ ≃ F × F where
  toFun q := (q.val.2.1, q.val.2.2.1)
  invFun p := ⟨(x-p.2,p.1,p.2,y-x-p.2), (reflected _ _ _ _ _ _ _).mpr
    ⟨rfl,rfl,fun a => (a trivial).elim,fun a => (a trivial).elim⟩⟩
  left_inv q := by
    rcases q with ⟨⟨u,h,z,v⟩,hq⟩
    obtain ⟨rfl,rfl,_⟩ := (reflected _ _ _ _ _ _ _).mp hq
    rfl
  right_inv _ := rfl

end SHIGURE.Ariadne.Network
