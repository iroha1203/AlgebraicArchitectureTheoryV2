import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTransportGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeDiagrams

/-! # Graphs of a fixed diagram and of every completion (Setting 22.4)

A local diagram is a functor table with identity and composition tests.
Its fixed identification records two local homomorphisms and both inverse
equations at each vertex. The naturality and fixed-part equations are
tested at every edge and vertex, with no finiteness hypothesis on shape.

## Implementation notes

Represent a specified identification in Definition 8.11 by its inverse pairs together
with the naturality squares. Recording only the forward natural transformation would
also include components lacking inverses, so it would not describe the required fixed
comparison.
-/

noncomputable section

universe u v w z r s t h

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits ConstrainedChanges

variable {J : Type u} [Category.{v} J] {C : Type w} [Category.{z} C]

/-- The naturality test on unverified pointwise inverse pairs. The directed
edge between vertices need not be invertible. -/
def NaturalEntries (F G : J ⥤ C)
    (t : Tables (fun j => Changes.Identification (F.obj j) (G.obj j))) : Prop :=
  ∀ {i j : J} (f : i ⟶ j), F.map f ≫ (t.value j).val.1 = (t.value i).val.1 ≫ G.map f

/-- A table of local isomorphisms passing the naturality test on every arrow. -/
abbrev NaturalTables (F G : J ⥤ C) :=
  {t : Tables (fun j => Changes.Identification (F.obj j) (G.obj j)) // NaturalEntries F G t}

namespace NaturalTables

variable {F G : J ⥤ C}

/-- Project the original table of component pairs. -/
abbrev entries (t : NaturalTables F G) := t.val

/-- The forward slots obey the edge test. -/
theorem natural (t : NaturalTables F G) {i j : J} (f : i ⟶ j) :
    F.map f ≫ (t.entries.value j).val.1 = (t.entries.value i).val.1 ≫ G.map f :=
  t.property f

/-- The component inverse laws give a natural isomorphism. -/
def assemble (t : NaturalTables F G) : F ≅ G :=
  NatIso.ofComponents (fun j => (Changes.identification _ _).symm (t.entries.value j)) t.natural

/-- Naturality of the inverse graphs is forced by the stated local tests. -/
theorem backward (t : NaturalTables F G) {i j : J} (f : i ⟶ j) :
    G.map f ≫ (t.entries.value j).val.2 = (t.entries.value i).val.2 ≫ F.map f :=
  t.assemble.inv.naturality f

/-- Record both directions at every vertex. -/
def read (α : F ≅ G) : NaturalTables F G where
  val := Tables.read fun j => Changes.identification _ _ (α.app j)
  property := fun f => α.hom.naturality f

/-- Assembly of the two component graphs of a given natural isomorphism recovers that
isomorphism. -/
theorem assemble_read (α : F ≅ G) : (read α).assemble = α := by
  apply Iso.ext
  ext j
  rfl

/-- Every vertex entry and its inverse survive the assembly of a natural table. -/
theorem read_assemble (t : NaturalTables F G) : read t.assemble = t := by
  apply Subtype.ext
  apply Tables.ext
  intro j
  rfl

/-- The fixed natural isomorphisms in Definition 8.11 are exactly the arrays passing the
graph and naturality tests. -/
def equivalence : (F ≅ G) ≃ NaturalTables F G :=
  ⟨read,assemble,assemble_read,read_assemble⟩

end NaturalTables

namespace Diagrams

variable {K : Type r} [Category.{s} K] (ι : K ⥤ J) (d : K ⥤ C)

/-- Local completion data before the recovery theorem, entirely on graphs. -/
abbrev Tables := Σ t : FunctorTables J C, NaturalTables (ι ⋙ t.assemble) d

/-- Remove only the terminal coordinate in the categorical two-fiber. -/
def displayed : DiagramCompletion ι d ≃ Σ D : J ⥤ C, (ι ⋙ D ≅ d) where
  toFun x := ⟨x.fst.of,fixedIdentification ι d x⟩
  invFun q := diagramCompletionObj ι d q.1 q.2
  left_inv := by
    rintro ⟨⟨D⟩,⟨⟨⟩⟩,α⟩
    change CategoricalPullback.mk (Core.mk D) _ (Core.isoMk α.hom.iso) = _
    congr 1
    apply Iso.ext
    rfl
  right_inv _ := rfl

/-- All actual completion objects correspond to the independently
specified vertex, arrow and fixed-identification tables. -/
def objects : DiagramCompletion ι d ≃ Tables ι d :=
  (displayed ι d).trans
    ((Equiv.sigmaCongrLeft' (β := fun D : J ⥤ C => ι ⋙ D ≅ d)
      FunctorTables.equivalence).trans (Equiv.sigmaCongrRight fun _ => NaturalTables.equivalence))

variable (x y : DiagramCompletion ι d)

/-- Graphs of invertible comparisons, retaining the fixed equation at
every fixed vertex. -/
abbrev Comparisons :=
  {t : NaturalTables x.fst.of y.fst.of //
    ∀ k, (t.entries.value (ι.obj k)).val.1 ≫ (fixedIdentification ι d y).hom.app k =
      (fixedIdentification ι d x).hom.app k}

/-- The entire Hom set, including stabilizers of the specified gluing. -/
def arrows : (x ⟶ y) ≃ Comparisons ι d x y where
  toFun f := ⟨NaturalTables.read f.fst.iso,fun k =>
    congrArg (fun a => a.hom.app k) (diagramCompletion_comparison ι d f)⟩
  invFun p := endpointFiberHom (diagramRestriction ι) (Core.mk d) (x := x) (y := y)
    (CoreHom.mk p.val.assemble) (by
      apply Core.hom_ext
      ext k
      exact p.property k)
  left_inv f := by
    apply CategoricalPullback.hom_ext
    · exact CoreHom.ext (NaturalTables.assemble_read f.fst.iso)
    · exact Discrete.instSubsingletonDiscreteHom _ _ |>.elim _ _
  right_inv p := Subtype.ext (NaturalTables.read_assemble p.val)

variable {D : Type t} [Category.{h} D] (N : C ≌ D) {d' : K ⥤ D} (δ : d ⋙ N.functor ≅ d')

/-- Theorem 22.5 on comparisons expressed entirely as local graph tests,
including the specified change of name of the fixed diagram. -/
def comparisonGraphs : (x ⟶ y) ≃ Comparisons ι d'
    ((reading ι d N.functor δ).obj x) ((reading ι d N.functor δ).obj y) :=
  letI := isEquivalence ι d N δ
  (reading ι d N.functor δ).asEquivalence.fullyFaithfulFunctor.homEquiv.trans
    (arrows ι d' _ _)

end Diagrams

end SHIGURE.Reconstruction.Relative
