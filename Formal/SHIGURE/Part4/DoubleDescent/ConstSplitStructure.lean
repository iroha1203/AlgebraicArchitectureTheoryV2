import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitNative

/-! # A simultaneous chart for the structural transitions of Section 10.1 -/

noncomputable section
namespace SHIGURE.ConstSplit
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Copying

universe u v
variable {S T : Scheme.{u}} {X Y Z : Type u}

variable {I : Type v} [Finite I] {σ : I → Signature.{u}} [∀ i, Finite (σ i).SortType]
  {A B : ∀ i, Structure (σ i)} [∀ i a, Finite ((A i).carrier a)]
  (f : ∀ i, constantStructure S (A i) ⟶ constantStructure S (B i))

/-- Use a single finite index of transitions and their retained sorts.
The signatures on different intersections need not be the same. -/
def transitions : Scheme.OpenCover.{u} S :=
  tableCover (I := Σ i, (σ i).SortType)
    (D := fun t => (A t.1).carrier t.2) (E := fun t => (B t.1).carrier t.2)
    (fun t => (f t.1).onSort t.2)

/-- On one chart, every structure map is exactly the copied native map,
with the same relations, domains and partial values. -/
theorem simultaneous_structure (s : S) (i : I) :
    restrictStructureMap ((transitions f).f s) (f i) =
      constantStructureMap ((transitions f).X s) (native (f i) s) := by
  apply SheafStructure.Hom.ext
  funext a
  exact simultaneous (I := Σ i, (σ i).SortType)
    (D := fun t => (A t.1).carrier t.2) (E := fun t => (B t.1).carrier t.2)
    (fun t => (f t.1).onSort t.2) s ⟨i, a⟩

/-- The same cover identifies the isomorphisms, including their inverses. -/
theorem simultaneous_iso (e : ∀ i, constantStructure S (A i) ≅ constantStructure S (B i))
    (s : S) (i : I) :
    let R := transitions (fun j => (e j).hom)
    (restrictStructureFunctor (σ i) (R.f s)).mapIso (e i) =
      (constantStructureFunctor (σ i) (R.X s)).mapIso (nativeIso (e i) s) := by
  apply Iso.ext
  exact simultaneous_structure (fun j => (e j).hom) s i

end SHIGURE.ConstSplit
