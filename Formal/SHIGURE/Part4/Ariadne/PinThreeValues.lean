import Formal.SHIGURE.Part4.Ariadne.PinThreeEquation

/-! # Realizing the shared value in Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin.Three
open AffineTower Quiver
variable (E I : Type)

variable (b allow : Bool)

/-- Values for a chosen internal candidate and arbitrary extra loops. -/
def tuple (y : F) (h : E → F) (e : Edge (Node E I)) : F :=
  match name E I e with
  | .z => mul b y
  | .y => y
  | .extra i => h i

/-- No face restricts the additional internal values. -/
theorem realizes (y : F) (h : E → F) :
    tuple E I b y h ∈ Set.range (read E I b allow) ↔ (allow = false → y = 0) :=
  (mem_read E I b allow _).trans (and_iff_right rfl)

/-- A nonzero candidate exhibits the difference between scopes. -/
theorem one_test (h : E → F) :
    tuple E I b 1 h ∈ Set.range (read E I b true) ∧
    tuple E I b 1 h ∉ Set.range (read E I b false) :=
  ⟨(realizes E I b true 1 h).mpr (fun e => (Bool.false_ne_true e.symm).elim),
    fun e => one_ne_zero ((realizes E I b false 1 h).mp e rfl)⟩

/-- In characteristic three the inverse of each multiplier is itself. -/
theorem involution (a : F) : mul b (mul b a) = a := by
  have h : ∀ c : Bool, ∀ x : ZMod 3, mul c (mul c x) = x := by decide
  exact h b a

/-- The exact shared relation of each region. -/
theorem shared_iff (a : F) :
    (∃ q : Obj E I b allow, read E I b allow q (loop E I .z) = a) ↔
    (allow = false → a = 0) := by
  constructor
  · rintro ⟨q, rfl⟩ hn
    obtain ⟨h, hy⟩ := (mem_read E I b allow _).mp ⟨q, rfl⟩
    rw [h, hy hn]
    cases b
    · rfl
    · exact add_zero _
  · intro ha
    have h : allow = false → mul b a = 0 := by
      intro hn
      rw [ha hn]
      cases b
      · rfl
      · exact add_zero _
    obtain ⟨q, hq⟩ := (realizes E I b allow (mul b a) 0).mpr h
    exact ⟨q, (congrFun hq _).trans (involution b a)⟩

end SHIGURE.Ariadne.Pin.Three
