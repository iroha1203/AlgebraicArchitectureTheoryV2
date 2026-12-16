import Formal.SHIGURE.Part4.Ariadne.SectionsData

/-! # Zero extension of relative cochains in Theorem 11.6

## Implementation notes

In each degree of (11.6), extend by zero using the original cell names.
The fixed cells inside the smaller piece retain their prescribed zero
values. Every new cell has value zero as well. This splits restriction
degree by degree, which avoids requiring a splitting of complexes.
-/

noncomputable section
namespace SHIGURE.Ariadne.Piece
universe u v
variable {I : Type u} (A : I → Type v) [∀ i, AddCommGroup (A i)]
  (P : Set I) {U V : Set I}

/-- Extend a relative cochain of Theorem 11.6 to all cells by zero. -/
def inflate (U : Set I) : Relative A P U →+ Global A P :=
  ((extend A U).comp (Relative A P U).subtype).codRestrict (Global A P) fun x => by
    change cut A P (extend A U x.val) = 0
    funext i
    by_cases hi : i.val ∈ U
    · exact (extend_mem A x.val hi).trans
        ((mem_relative A P _).mp x.property ⟨i.val, hi⟩ i.property)
    · exact extend_out A x.val hi

/-- The value of `inflate` at a cell of the given piece is the original value. -/
theorem inflate_mem (x : Relative A P U) {i : I} (hi : i ∈ U) :
    (inflate A P U x).val i = x.val ⟨i, hi⟩ :=
  extend_mem A x.val hi

/-- The support of `inflate` is contained in the given piece. -/
theorem inflate_out (x : Relative A P U) {i : I} (hi : i ∉ U) :
    (inflate A P U x).val i = 0 :=
  extend_out A x.val hi

/-- Global restriction in Theorem 11.6 recovers the cochain used for `inflate`. -/
theorem project_inflate (x : Relative A P U) :
    project A P U (inflate A P U x) = x :=
  Subtype.ext (cut_extend A x.val)

/-- Every relative cochain on a piece has a global extension in its degree. -/
theorem project_surjective (U : Set I) : Function.Surjective (project A P U) :=
  fun x => ⟨inflate A P U x, project_inflate A P x⟩

/-- For a cochain supported in a subpiece, test the fixed cells there.
This supplies the relative condition for `prolong` in (11.6). -/
theorem mem_relative_of_res (h : U ⊆ V) (y : Values A V)
    (hy : res A h y ∈ Relative A P U) (hzero : ∀ i : V, i.val ∉ U → y i = 0) :
    y ∈ Relative A P V := by
  refine (mem_relative A P y).mpr fun i hi => ?_
  by_cases hu : i.val ∈ U
  · exact (mem_relative A P _).mp hy ⟨i.val, hu⟩ hi
  · exact hzero i hu

/-- Extend along an inclusion, as for the overlap inside either piece of (11.6). -/
def prolong (h : U ⊆ V) : Relative A P U →+ Relative A P V :=
  ((cut A V).comp ((extend A U).comp (Relative A P U).subtype)).codRestrict
    (Relative A P V) fun x =>
      mem_relative_of_res A P h (cut A V (extend A U x.val))
        (by rw [res_cut, cut_extend]; exact x.property)
        (fun _ hi => extend_out A x.val hi)

/-- The old coordinates of `prolong` agree with those of the input. -/
theorem prolong_mem (h : U ⊆ V) (x : Relative A P U) {i : V} (hi : i.val ∈ U) :
    (prolong A P h x).val i = x.val ⟨i.val, hi⟩ :=
  inflate_mem A P x hi

/-- All newly included cells have zero value under `prolong`. -/
theorem prolong_out (h : U ⊆ V) (x : Relative A P U) {i : V} (hi : i.val ∉ U) :
    (prolong A P h x).val i = 0 :=
  inflate_out A P x hi

/-- The degreewise splitting used for the difference map of (11.6). -/
theorem restrict_prolong (h : U ⊆ V) (x : Relative A P U) :
    restrict A P h (prolong A P h x) = x :=
  (restrict_project A P h (inflate A P U x)).trans (project_inflate A P x)

/-- Every relative cochain on the overlap extends to either piece in (11.6). -/
theorem restrict_surjective (h : U ⊆ V) : Function.Surjective (restrict A P h) :=
  fun x => ⟨prolong A P h x, restrict_prolong A P h x⟩

end SHIGURE.Ariadne.Piece
