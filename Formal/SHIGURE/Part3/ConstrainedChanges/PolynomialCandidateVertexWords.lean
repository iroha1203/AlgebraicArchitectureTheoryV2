import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexIncidence
import Mathlib.CategoryTheory.Quotient

/-! # Expand original indexing words at each of their source sorts -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
open CategoryTheory
variable (V : VertexSignatures)

/-- A composable word in the generators of the original vertex graph. -/
inductive Word (a : Fin V.vertexCount) : Fin V.vertexCount → Type
  | nil : Word a a
  | snoc (g : Fin V.generatorCount) (p : Word a (V.source g)) : Word a (V.target g)

variable {V}
/-- Follow the successive generator sort maps to send an original source sort to its sort at the
word's target vertex. -/
def Word.onSort {a : Fin V.vertexCount} : ∀ {b}, V.Word a b → V.SortAt a → V.SortAt b
  | _, .nil, s => s
  | _, .snoc g p, s => V.onSort g (p.onSort s)

/-- Read the word as the typed path of its state components along the successive sorts. -/
def Word.sortPath {a : Fin V.vertexCount} :
    ∀ {b} (p : V.Word a b) (s : V.SortAt a),
      Quiver.Path (⟨V.signature.originalSort s.val⟩ : Vertex V.signature)
        ⟨V.signature.originalSort (p.onSort s).val⟩
  | _, .nil, _ => .nil
  | _, .snoc g p, s => (p.sortPath s).comp (V.statePath g (p.onSort s))

/-- Endpoint type compatibility of two original words; the input contains
no equation on interpreted linear maps. -/
structure Relation (V : VertexSignatures) where
  source : Fin V.vertexCount
  target : Fin V.vertexCount
  lhs : V.Word source target
  rhs : V.Word source target
  targetSort : ∀ s : V.SortAt source, lhs.onSort s = rhs.onSort s

/-- One original path relation expands at every source sort, with endpoints
transported along the declared sort agreement. -/
def Relation.expand (r : Relation V) (s : V.SortAt r.source) : Parallel V.signature where
  source := ⟨V.signature.originalSort s.val⟩
  target := ⟨V.signature.originalSort (r.lhs.onSort s).val⟩
  lhs := r.lhs.sortPath s
  rhs := (r.targetSort s).symm ▸ r.rhs.sortPath s

/-- A vertex of the original indexing category, before any sort or frame expansion. -/
structure IndexVertex (V : VertexSignatures) where
  val : Fin V.vertexCount

/-- The original generating arrows have their actual vertex incidence. -/
inductive IndexEdge (V : VertexSignatures) : IndexVertex V → IndexVertex V → Type
  | named (g : Fin V.generatorCount) : IndexEdge V ⟨V.source g⟩ ⟨V.target g⟩

instance (V : VertexSignatures) : Quiver (IndexVertex V) where
  Hom := IndexEdge V

/-- Read a written word in the actual free category of the original vertex graph. -/
def Word.indexPath {a : Fin V.vertexCount} :
    ∀ {b}, V.Word a b → Quiver.Path (⟨a⟩ : IndexVertex V) ⟨b⟩
  | _, .nil => .nil
  | _, .snoc g p => p.indexPath.cons (.named g)

/-- An original relation is imposed once, at its original vertices. -/
inductive IndexRel {q : ℕ} (relations : Fin q → Relation V) : HomRel (Paths (IndexVertex V))
  | written (i : Fin q) : IndexRel relations
      (X := (Paths.of (IndexVertex V)).obj ⟨(relations i).source⟩)
      (Y := (Paths.of (IndexVertex V)).obj ⟨(relations i).target⟩)
      (relations i).lhs.indexPath (relations i).rhs.indexPath

/-- The presented small category of the original diagram. -/
abbrev IndexCategory {q : ℕ} (relations : Fin q → Relation V) :=
  CategoryTheory.Quotient (IndexRel relations)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
