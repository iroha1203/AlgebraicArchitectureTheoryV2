import Formal.SHIGURE.Part4.Ariadne.SectionsData
import Mathlib.Algebra.Exact

/-! # The restriction pair and signed difference in (11.6)

## Implementation notes

The difference is left minus right. A pair that agrees on the
intersection is glued cell by cell with priority given to the left.
The covering hypothesis is needed for uniqueness, not for existence.
-/

noncomputable section
namespace SHIGURE.Ariadne.Piece
universe u v w
variable {I : Type u} (A : I → Type v) [∀ i, AddCommGroup (A i)]
  (P : Set I) {U V W : Set I}

variable (U V)

/-- The first map in (11.6) in a fixed degree. -/
def pair : Global A P →+ Relative A P U × Relative A P V :=
  (project A P U).prod (project A P V)

/-- The second map in (11.6) in a fixed degree. -/
def difference : Relative A P U × Relative A P V →+ Relative A P (U ∩ V) where
  toFun x := restrict A P Set.inter_subset_left x.1 - restrict A P Set.inter_subset_right x.2
  map_zero' := by rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero, sub_zero]
  map_add' x y := by
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add, add_sub_add_comm]

/-- A cover detects all cells, including those outside the fixed part. -/
theorem pair_injective (h : ∀ i, i ∈ U ∨ i ∈ V) : Function.Injective (pair A P U V) := by
  intro a b e
  apply Subtype.ext
  funext i
  rcases h i with hi | hi
  · exact congrFun (congrArg (fun x => x.1.val) e) ⟨i, hi⟩
  · exact congrFun (congrArg (fun x => x.2.val) e) ⟨i, hi⟩

/-- The kernel is the image even without assuming coverage. -/
theorem pair_exact : Function.Exact (pair A P U V) (difference A P U V) := by
  classical
  rintro ⟨x, y⟩
  change restrict A P _ x - restrict A P _ y = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro e
    let d : ∀ i, A i := fun i => if hi : i ∈ U then x.val ⟨i, hi⟩ else extend A V y.val i
    have hd : cut A P d = 0 := by
      funext i
      rw [cut_apply]
      dsimp only [d]
      split
      · exact (mem_relative A P _).mp x.property _ i.property
      · by_cases hi : i.val ∈ V
        · rw [extend_mem A _ hi]
          exact (mem_relative A P _).mp y.property _ i.property
        · exact extend_out A _ hi
    refine ⟨⟨d, hd⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · exact funext fun i => dif_pos i.property
    · funext i
      change d i.val = y.val i
      dsimp only [d]
      split
      · next hi => exact congrFun (congrArg Subtype.val e) ⟨i.val, hi, i.property⟩
      · exact extend_mem A _ i.property
  · rintro ⟨d, he⟩
    have hx : project A P U d = x := congrArg Prod.fst he
    have hy : project A P V d = y := congrArg Prod.snd he
    rw [← hx, ← hy]
    rfl

end SHIGURE.Ariadne.Piece
