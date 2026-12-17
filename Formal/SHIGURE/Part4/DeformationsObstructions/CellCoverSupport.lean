import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverMeet
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeSupport

/-! # Cellwise supports in the ordered Čech diagram of a closed cover

The closed cover of the presentation supplies the global set of names. On each
intersection in Section 12.4, the indices containing a fixed cell determine
the simplex used for its cochain component.
-/

noncomputable section
namespace SHIGURE.Ariadne.CellCover
open CategoryTheory Opposite Quiver Cech
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {I : Type} (U : I → Closed K)

/-- The four coverage conditions give the entire set of names for the augmentation. -/
theorem whole_eq (h : Closed.Covers U) : whole (sets U) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  change x ∈ ⋃ i, sets U i
  apply Set.mem_iUnion.mpr
  rcases x with (v | e | f | g)
  · exact h.vertices v
  · exact h.edges e
  · exact h.faces f
  · exact h.triples g

variable [Finite I] [LinearOrder I] {d : ℕ} (a : Simplex I d)

/-- Transfer the ordered intersection test through the decoding of a finite region. -/
private theorem mem_supported (x : Name K) :
    x ∈ names (part U (overlap (sets U) a)) ↔ Cone.Supported {i | x ∈ sets U i} a :=
  (Set.ext_iff.mp (names_part U (overlap (sets U) a)) x).trans (mem_overlap (sets U) a x)

/-- Support for the vertex component includes isolated vertices. -/
theorem vertices (x : V) :
    x ∈ (part U (overlap (sets U) a)).vertices ↔ Cone.Supported {i | x ∈ (U i).vertices} a :=
  mem_supported U a (.inl x)

/-- Support for an edge component uses the individual name even for parallel edges. -/
theorem edges (x : Edge V) :
    x ∈ (part U (overlap (sets U) a)).edges ↔ Cone.Supported {i | x ∈ (U i).edges} a :=
  mem_supported U a (.inr (.inl x))

/-- Support for a face component tests the named relation on each selected piece. -/
theorem faces (x : K.F) :
    x ∈ (part U (overlap (sets U) a)).faces ↔ Cone.Supported {i | x ∈ (U i).faces} a :=
  mem_supported U a (.inr (.inr (.inl x)))

/-- Support for a three-cell component tests the named cell comparing two scripts. -/
theorem triples (x : K.G) :
    x ∈ (part U (overlap (sets U) a)).triples ↔ Cone.Supported {i | x ∈ (U i).triples} a :=
  mem_supported U a (.inr (.inr (.inr x)))

end SHIGURE.Ariadne.CellCover
