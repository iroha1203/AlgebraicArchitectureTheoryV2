import Formal.SHIGURE.Part4.Ariadne.PinThreeShared

/-! # Both permission sets in the example of Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin.Three
open AffineTower Quiver
variable (E I : Type)

open CategoryTheory

/-- There is a single shared coordinate. -/
def z : Edge W := ⟨Quiver.SingleObj.star Unit, Quiver.SingleObj.star Unit, ()⟩

/-- Every vector on the one-edge presentation is constant. -/
theorem only_z (e : Edge W) : e = z := by
  rcases e with ⟨x, y, f⟩
  cases x
  cases y
  change Unit at f
  cases f
  rfl

/-- Proposition 11.10. Compute the shared relation on the actual
shared presentation, with any number of extra internal generators. -/
theorem mem_image (b allow : Bool) (a : Edge W → F) :
    a ∈ image (project E I b allow) ↔ (allow = false → a = 0) := by
  constructor
  · rintro ⟨q, rfl⟩ hn
    change ((project E I b allow).obj q).value = _
    rw [project_value, (shared_iff E I b allow (read E I b allow q (loop E I .z))).mp ⟨q, rfl⟩ hn]
    rfl
  · intro h
    obtain ⟨q, hq⟩ := (shared_iff E I b allow (a z)).mpr (fun hn => congrFun (h hn) z)
    refine ⟨q, ?_⟩
    change ((project E I b allow).obj q).value = _
    rw [project_value, hq]
    exact funext fun e => congrArg a (only_z e).symm

/-- For either word, forbidding the candidate gives only zero. -/
theorem denied (b : Bool) : image (project E I b false) = {0} := by
  ext a
  rw [mem_image, Set.mem_singleton_iff]
  exact ⟨fun h => h rfl, fun h _ => h⟩

/-- Allowing the internal candidate realizes all three shared values. -/
theorem allowed (b : Bool) : image (project E I b true) = Set.univ := by
  ext a
  rw [mem_image]
  exact ⟨fun _ => trivial, fun _ h => (Bool.false_ne_true h.symm).elim⟩

/-- The two arbitrary extensions agree on existence after actual
strict composition with each external environment, for both scopes. -/
theorem context (E' I' : Type) (b b' allow : Bool) {J : Type*} [Groupoid J]
    (g : J ⥤ Expose.Reading (Edge W → F) (W → Vertical (linear F F) (point F F))) :
    Nonempty (StrictPair.Pair (project E I b allow) g Set.univ Set.univ) ↔
    Nonempty (StrictPair.Pair (project E' I' b' allow) g Set.univ Set.univ) := by
  have h : image (project E I b allow) = image (project E' I' b' allow) := by
    ext a
    rw [mem_image, mem_image]
  rw [(strictJoin _ g).nonempty_congr, (strictJoin _ g).nonempty_congr, join_iff, join_iff]
  exact iff_of_eq (congrArg (fun s => (s ∩ image g).Nonempty) h)

end SHIGURE.Ariadne.Pin.Three
