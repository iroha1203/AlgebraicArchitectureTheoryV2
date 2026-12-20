import Formal.SHIGURE.Part6.LocalVisibilityGluing.LocalCandidates
import Formal.SHIGURE.Part1.ContextSupports
import Formal.SHIGURE.Part4.Ariadne.CellDiagramOverlap

/-! # Support assignments from declaration and cell covers

The support observation after Theorem 20.22.

## Implementation notes

For declaration covers we work inside the declarations of the covered
context and take dependency closures, including the Law declarations.
For closed cell presentations we retain names in all four degrees and
take the support common to all closed parts containing a given cell.
This makes the overlap agree with the native intersection of Chapter 11
and includes the dependencies of paths and rewrite scripts.
-/

namespace SHIGURE.LocalVisibility

universe u v w t i x

/-- Support containment after reindexing tests by the selected host patch. -/
theorem assign_inside {V : Type v} {I : Type i} {B : Type u} {D : V → Type x}
    (patch : I → Set V) (s : B → Set V) (test : ∀ b, ((v : s b) → D v) → Prop)
    (owner : B → I) (h : ∀ b, s b ⊆ patch (owner b)) :
    ∀ i a, (Rules.assign owner s test).support i a ⊆ patch i := by
  rintro _ ⟨b, rfl⟩
  exact h b

section Declarations

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (C : DeclarationCover U)

/-- The patch of a Chapter 3 cover expressed in the ambient coordinate set. -/
def declarationPatch (i : C.Index) : Set U.declarations :=
  {d | d.val ∈ (C.piece i).declarations}

/-- Every declaration coordinate is covered, including the Law declarations. -/
theorem declaration_cover (d : U.declarations) : ∃ i, d ∈ declarationPatch C i :=
  C.covers d.property

/-- The complete dependency support of one retained declaration. -/
def declarationSupport (d : U.declarations) : Set U.declarations :=
  {e | e.val ∈ (DeclarationContext.closure {d.val}).declarations}

/-- A piece keeping a declaration contains its whole dependency closure. -/
theorem declaration_inside (d : U.declarations) :
    declarationSupport d ⊆ declarationPatch C (C.index d.property) := by
  have h : DeclarationContext.closure {d.val} ≤ C.piece (C.index d.property) :=
    DeclarationContext.closure_le_iff.mpr (Set.singleton_subset_iff.mpr (C.mem_index d.property))
  exact fun _ he => h he

/-- Chapter 3 supplies the support premise used for `Rules.candidates` in
Construction 20.21 from the cover alone. -/
theorem declaration_assign {D : U.declarations → Type x}
    (test : ∀ d, ((v : declarationSupport (U := U) d) → D v) → Prop) :
    ∀ i a, (Rules.assign (fun d : U.declarations => C.index d.property)
      declarationSupport test).support i a ⊆ declarationPatch C i :=
  assign_inside _ _ _ _ (declaration_inside C)

/-- In particular the piece chosen for a Law covers its input, conclusion
and all registered coefficient references. -/
theorem law_inside (name : P.laws.LawName) (h : Declaration.law name ∈ U.declarations) :
    Declaration.declaredLawSupport name ⊆ (C.piece (C.index h)).declarations :=
  Declaration.declaredLawSupport_subset_of_mem (C.mem_index h)

end Declarations

section Cells

open Ariadne
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,w,t} V} {I : Type i}

/-- Named coordinates of a cell presentation through degree three. -/
abbrev Cell (K : Cells V) := V ⊕ Edge V ⊕ K.F ⊕ K.G

/-- All declarations retained by a Chapter 11 closed part. -/
def region (U : Closed K) : Set (Cell K)
  | .inl a => a ∈ U.vertices
  | .inr (.inl e) => e ∈ U.edges
  | .inr (.inr (.inl f)) => f ∈ U.faces
  | .inr (.inr (.inr g)) => g ∈ U.triples

/-- The coordinates compared on overlaps are exactly the shared
declarations of the intersection in Corollary 11.25. -/
theorem region_inter (U W : Closed K) :
    region (U.inter W) = region U ∩ region W := by
  apply Set.ext
  rintro (a | e | f | g) <;> exact Iff.rfl

/-- The support of a cell consists of the declarations required by every
closed part containing that cell. -/
def cellSupport (c : Cell K) : Set (Cell K) :=
  {d | ∀ U : Closed K, c ∈ region U → d ∈ region U}

/-- Both endpoint coordinates really occur in the support of an edge. -/
theorem endpoints_mem (e : Edge V) :
    Sum.inl e.1 ∈ cellSupport (K := K) (.inr (.inl e)) ∧
      Sum.inl e.2.1 ∈ cellSupport (K := K) (.inr (.inl e)) :=
  ⟨fun U h => (U.edge e h).1, fun U h => (U.edge e h).2⟩

variable (U : I → Closed K) (cover : Closed.Covers U)

/-- Closed covers in Chapter 11 yield coordinate covers, even in the
presence of isolated vertices and empty paths. -/
theorem region_cover (h : Closed.Covers U) (c : Cell K) : ∃ i, c ∈ region (U i) := by
  rcases c with a | e | f | g
  · exact h.vertices a
  · exact h.edges e
  · exact h.faces f
  · exact h.triples g

/-- Chapter 11 supplies the support premise of Construction 20.21.
Each individual cell test can be assigned along the existing cover. -/
theorem cell_assign {D : Cell K → Type x}
    (test : ∀ c, ((v : cellSupport (K := K) c) → D v) → Prop) :
    ∀ i a, (Rules.assign (fun c => (region_cover U cover c).choose)
      cellSupport test).support i a ⊆ region (U i) :=
  assign_inside (fun i => region (U i)) _ _ _
    (fun c _ hd => hd _ (region_cover U cover c).choose_spec)

end Cells
end SHIGURE.LocalVisibility
