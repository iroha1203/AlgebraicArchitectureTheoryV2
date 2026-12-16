import Formal.SHIGURE.Part4.Ariadne.SectionsPair
import Formal.SHIGURE.Part4.Ariadne.SectionsExtension

/-! # Degreewise short exactness in (11.6) -/

noncomputable section
namespace SHIGURE.Ariadne.Piece
universe u v w
variable {I : Type u} (A : I → Type v) [∀ i, AddCommGroup (A i)]
  (P : Set I) {U V W : Set I}

variable (U V)

/-- The signed difference is split onto the intersection as a group map.
The extension need not be natural with respect to the differentials. -/
theorem difference_lift (z : Relative A P (U ∩ V)) :
    difference A P U V (prolong A P Set.inter_subset_left z, 0) = z := by
  change restrict A P _ (prolong A P _ z) - restrict A P _ 0 = z
  rw [restrict_prolong, map_zero, sub_zero]

/-- Exactness for each group of cells, independently of the attaching maps. -/
theorem short_exact (h : ∀ i, i ∈ U ∨ i ∈ V) :
    Function.Injective (pair A P U V) ∧
    Function.Exact (pair A P U V) (difference A P U V) ∧
    Function.Surjective (difference A P U V) :=
  ⟨pair_injective A P U V h, pair_exact A P U V, fun z => ⟨_, difference_lift A P U V z⟩⟩

end SHIGURE.Ariadne.Piece
