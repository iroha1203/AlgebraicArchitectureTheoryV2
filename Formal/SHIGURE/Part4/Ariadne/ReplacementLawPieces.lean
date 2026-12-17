import Formal.SHIGURE.Part4.Ariadne.ReplacementLawData
import Formal.SHIGURE.Part4.Ariadne.PatchData
import Formal.SHIGURE.Part4.Ariadne.StrictPairData

/-! # Erasing the shared declaration in Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement.MissingLaw
open CategoryTheory AffineTower ParallelEdges
local notation "R" => ops (0 : Bool → F)

/-- The exterior retains y but never inspects the mixed face. -/
def outside : Closed cells where
  vertices := Set.univ
  edges := {side false}
  faces := ∅
  triples := ∅
  edge _ _ := ⟨trivial,trivial⟩
  face _ h := h.elim
  triple _ h := h.elim

/-- The internal piece still has x and the full true face. The false
face is missing on both sides, so Corollary 11.25 cannot be applied. -/
theorem not_cover : ¬Closed.Covers (Mayer.pieces (region true) outside) := by
  intro h
  obtain ⟨i,hi⟩ := h.faces false
  cases i
  · exact (show False from hi)
  · exact Bool.false_ne_true hi

/-- Retaining the missed Law in either closed presentation would
require retaining the two edge declarations together. -/
theorem both (U : Closed cells) (h : false ∈ U.faces) :
    e ∈ U.edges ∧ side false ∈ U.edges :=
  ⟨(U.face false h).2.2.1.2,(U.face false h).2.2.2.2⟩

/-- The released fixed part is empty in all dimensions. -/
theorem empty_sub (U : Closed cells) : released.Sub U :=
  ⟨Set.empty_subset _, Set.empty_subset _, Set.empty_subset _, Set.empty_subset _⟩

/-- Intentionally declare nothing, even on vertices. -/
abbrev forgetAll (U : Closed cells) :=
  Patch.restrict (diagram 0) released (empty_sub U)

/-- The spurious pullback uses only that empty declaration. -/
abbrev Erased := StrictPair.Pair (forgetAll (region true)) (forgetAll outside) Set.univ Set.univ

/-- The empty reading accepts the internal value x and the external value y
independently. Both sides are restrictions of genuine repairs. -/
def mix (x y : F) : Erased where
  left := LocalRepair.ofGlobal (constant x) (region true)
  right := LocalRepair.ofGlobal (constant y) outside
  internal := trivial
  external := trivial
  same := LocalRepair.ext_inside fun d => d.property.elim

end SHIGURE.Ariadne.Replacement.MissingLaw
