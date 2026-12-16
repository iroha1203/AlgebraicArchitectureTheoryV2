import Formal.SHIGURE.Part4.Ariadne.PieceCoordinates
import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Relative cochains on a subset of cells in Theorem 11.6

## Implementation notes

Keep the ambient names and use the kernel of the restriction to the
actual intersection. The global group is definitionally the kernel
used in Construction 11.2, without identifying functions on the whole
set with functions on its subtype.
-/

noncomputable section
namespace SHIGURE.Ariadne.Piece
universe u v w
variable {I : Type u} (A : I → Type v) [∀ i, AddCommGroup (A i)]
  (P : Set I) {U V W : Set I}

/-- Relative cochains on the ambient presentation. -/
abbrev Global := (cut A P).ker

/-- The relative group on a piece, in any one of the four degrees. -/
abbrev Relative (U : Set I) :=
  (res A (show P ∩ U ⊆ U from Set.inter_subset_right)).ker

/-- Only the fixed cells in the piece contribute to the condition. -/
theorem mem_relative (x : Values A U) :
    x ∈ Relative A P U ↔ ∀ i : U, i.val ∈ P → x i = 0 :=
  ⟨fun h i hi => congrFun (show res A (show P ∩ U ⊆ U from Set.inter_subset_right) x = 0
    from h) ⟨i.val, hi, i.property⟩, fun h => funext fun i => h ⟨i.val, i.property.2⟩ i.property.1⟩

/-- Global restriction with the fixed values retained. -/
def project (U : Set I) : Global A P →+ Relative A P U where
  toFun x := ⟨cut A U x.val, (mem_relative A P _).mpr fun i hi =>
    congrFun (show cut A P x.val = 0 from x.property) ⟨i.val, hi⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction between relative groups. -/
def restrict (h : U ⊆ V) : Relative A P V →+ Relative A P U where
  toFun x := ⟨res A h x.val, (mem_relative A P _).mpr fun i hi =>
    (mem_relative A P _).mp x.property ⟨i.val, h i.property⟩ hi⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The restriction through any intermediate subset is the same map. -/
theorem restrict_project (h : U ⊆ V) (d : Global A P) :
    restrict A P h (project A P V d) = project A P U d := rfl

/-- Restriction is transitive on all relative groups. -/
theorem restrict_trans (h : U ⊆ V) (k : V ⊆ W) (d : Relative A P W) :
    restrict A P h (restrict A P k d) = restrict A P (h.trans k) d := rfl

end SHIGURE.Ariadne.Piece
