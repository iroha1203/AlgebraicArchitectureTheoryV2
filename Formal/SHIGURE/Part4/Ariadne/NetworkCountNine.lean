import Formal.SHIGURE.Part4.Ariadne.NetworkCountTable

/-! # The complete numerical table of Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

/-- Include the difference of inputs beside each row of cardinalities. -/
def entry (q : F × F) := (q.2 - q.1, counts true q.1 q.2)

/-- The actual nine rows of the network, in the input order of the text.
The equality of the corresponding class counts is `class_table`. -/
theorem nine :
    [(0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (2,0), (2,1), (2,2)].map entry =
      [(0,3,3,3,9), (1,0,3,3,9), (2,0,3,3,9),
       (2,0,3,3,9), (0,3,3,3,9), (1,0,3,3,9),
       (1,0,3,3,9), (2,0,3,3,9), (0,3,3,3,9)] := by
  simp only [List.map_cons, List.map_nil, entry, original_counts]
  decide

end SHIGURE.Ariadne.Network
