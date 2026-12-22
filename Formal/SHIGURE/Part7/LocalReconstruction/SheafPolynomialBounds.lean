import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialCategory

/-! # Bounded locally free tables and the fixed-rank Part 3 category

## Implementation notes

Select models by the prescribed ranks and independent high-coefficient
tests for the total operations and quantities. Use the full subcategory,
so no rank or coefficient test deletes comparisons between eligible
objects. The target of assembly is the original bounded model category,
which retains the actual model Laws on every test scheme.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial

open AlgebraicGeometry CategoryTheory PolynomialRealizations

noncomputable section

variable {X : Scheme.{u}} {σ : Signature.{u}}

/-- Independent chart-degree tests for every named operation and quantity. -/
def Primitives.Bounded (G : Primitives X σ) (d : SheafPolynomialDegreeBounds σ) : Prop :=
  (∀ f, (G.total f).Bounded (d.total f)) ∧ ∀ q, (G.quantity q).Bounded (d.quantity q)

/-- The original degree condition is both preserved and reflected, name by name. -/
theorem Primitives.bounded_iff (G : Primitives X σ) (d : SheafPolynomialDegreeBounds σ) :
    G.Bounded d ↔ G.assemble.HasDegreeBounds d := by
  exact and_congr
    (forall_congr' fun f => (G.total f).bounded_iff (d.total f))
    (forall_congr' fun q => (G.quantity q).bounded_iff (d.quantity q))

/-- Degrees are unchanged upon reading an independently supplied structure. -/
theorem Primitives.bounded_read_iff (A : SheafPolynomialStructure X σ)
    (d : SheafPolynomialDegreeBounds σ) : (read A).Bounded d ↔ A.HasDegreeBounds d := by
  rw [bounded_iff, assemble_read]

namespace ModelTable

variable (X : Scheme.{u}) (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature)

/-- Require the original ranks and exactly the high-coefficient conditions on each chart. -/
def tableCondition : ObjectProperty (ModelTable X T) :=
  fun A => A.rank = rank ∧ A.data.Bounded d

/-- The full category on these objects retains every local linear comparison. -/
abbrev Bounded := (tableCondition X T rank d).FullSubcategory

variable {X T rank d}

/-- All tables of the original bounded object with its specified ranks and degrees. -/
def boundedRead (A : SheafPolynomialModel X T rank d) : Bounded X T rank d :=
  ⟨read (LocallyFreePolynomialModels.ofBounded A), rfl,
    (Primitives.bounded_read_iff A.str d).mpr A.bounded⟩

/-- Assemble the original Law-bearing model with the recovered degree proof. -/
def boundedAssemble (G : Bounded X T rank d) : SheafPolynomialModel X T rank d where
  str := G.obj.data.assemble
  carrierRank s := by
    rw [← congrFun G.property.1 s]
    exact G.obj.carrierRank s
  bounded := (G.obj.data.bounded_iff d).mp G.property.2
  holds := G.obj.laws

/-- The bounded round trip restores the actual original model on the original base. -/
theorem boundedAssemble_read (A : SheafPolynomialModel X T rank d) :
    boundedAssemble (boundedRead A) = A :=
  SheafPolynomialModel.ext (Primitives.assemble_read A.str)

/-- The converse restores both rank labels and all the graph tests. -/
theorem boundedRead_assemble (G : Bounded X T rank d) :
    boundedRead (boundedAssemble G) = G :=
  ObjectProperty.FullSubcategory.ext
    (ModelTable.ext G.property.1.symm (Primitives.read_assemble G.obj.data))

/-- The local comparison is the family of sheaf maps with its preservation tests. -/
def boundedMap {G K : Bounded X T rank d} (H : G ⟶ K) :
    boundedAssemble G ⟶ boundedAssemble K :=
  ⟨(Hom.assemble H.hom).onSort, (Hom.assemble H.hom).total_comm,
    (Hom.assemble H.hom).quantity_comm⟩

/-- The inverse uses the same section and point readings on every original sort. -/
def boundedReadMap {G K : Bounded X T rank d} (H : boundedAssemble G ⟶ boundedAssemble K) :
    G ⟶ K :=
  ObjectProperty.homMk (Hom.read ⟨H.onSort, H.total_comm, H.quantity_comm⟩)

/-- The bounded-arrow round trip retains all original sheaf maps. -/
theorem boundedMap_read {G K : Bounded X T rank d}
    (H : boundedAssemble G ⟶ boundedAssemble K) : boundedMap (boundedReadMap H) = H :=
  SheafPolynomialHom.ext (funext fun s => Comparison.assemble_read (H.onSort s))

/-- The bounded-arrow round trip retains each original section and test table. -/
theorem boundedReadMap_assemble {G K : Bounded X T rank d} (H : G ⟶ K) :
    boundedReadMap (boundedMap H) = H :=
  ObjectProperty.hom_ext _ (Hom.read_assemble H.hom)

variable (X T rank d)

/-- The assembly functor into the fixed-rank, fixed-degree category of Part 3. -/
def boundedAssembly : Bounded X T rank d ⥤ SheafPolynomialModel X T rank d where
  obj := boundedAssemble
  map := boundedMap
  map_id G := by
    apply SheafPolynomialHom.ext
    exact congrArg LocallyFreePolynomialModels.Hom.onSort (Hom.assemble_identity G.obj)
  map_comp F G := by
    apply SheafPolynomialHom.ext
    exact congrArg LocallyFreePolynomialModels.Hom.onSort (Hom.assemble_comp F.hom G.hom)

/-- The preserved comparison class remains the whole Hom under the degree restriction. -/
def boundedFullyFaithful : (boundedAssembly X T rank d).FullyFaithful where
  preimage := boundedReadMap
  map_preimage := boundedMap_read
  preimage_map := boundedReadMap_assemble

/-- Read every local table of an actual bounded model and each accompanying comparison. -/
def boundedReading : SheafPolynomialModel X T rank d ⥤ Bounded X T rank d :=
  ReadingFunctor.reading (boundedFullyFaithful X T rank d) boundedRead boundedAssemble_read

/-- The strict inverse identity on the Part 3 model category. -/
theorem boundedReading_assembly :
    boundedReading X T rank d ⋙ boundedAssembly X T rank d = 𝟭 _ :=
  ReadingFunctor.reading_assembly (boundedFullyFaithful X T rank d)
    boundedRead boundedAssemble_read

/-- The strict inverse identity on the bounded local tables. -/
theorem boundedAssembly_reading :
    boundedAssembly X T rank d ⋙ boundedReading X T rank d = 𝟭 _ :=
  ReadingFunctor.assembly_reading (boundedFullyFaithful X T rank d)
    boundedRead boundedAssemble_read boundedRead_assemble

/-- Theorem 22.2a(3). Reconstruction exactly at the prescribed ranks and degrees. -/
def boundedEquivalence : Bounded X T rank d ≌ SheafPolynomialModel X T rank d :=
  CategoryTheory.Equivalence.mk (boundedAssembly X T rank d) (boundedReading X T rank d)
    (eqToIso (boundedAssembly_reading X T rank d).symm) (eqToIso (boundedReading_assembly X T rank d))

end ModelTable

end

end SHIGURE.Reconstruction.SheafPolynomial
