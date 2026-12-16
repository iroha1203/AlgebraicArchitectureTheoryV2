import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitSimultaneous
import Formal.SHIGURE.Part2.Recovery.StructureMaps

/-! # Reading transitions between native structures at the same point -/

noncomputable section
namespace SHIGURE.ConstSplit
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Copying

universe u v
variable {S T : Scheme.{u}} {X Y Z : Type u}
variable {sig : Signature.{u}} {A B C : Structure sig}

/-- A map between two split structures has a native value at any specified point.
The native sections and evaluation maps preserve all relations and partial graphs. -/
def native (f : constantStructure S A ⟶ constantStructure S B) (s : S) : A ⟶ B :=
  let T := Over.mk (𝟙 S)
  (evaluateConstantSections B T s).comp ((f.sections (op T)).comp (constantSections A T))

/-- Native evaluation reads the actual table on each carrier. -/
theorem native_onSort (f : constantStructure S A ⟶ constantStructure S B) (s : S)
    (a : sig.SortType) : (native f s).onSort a = read (f.onSort a) s := rfl

/-- Identities of split structures have identity table. -/
theorem native_id (s : S) (A : Structure sig) : native (𝟙 (constantStructure S A)) s = 𝟙 A :=
  StructureMap.ext fun _ _ => rfl

/-- Evaluate a pair of composable structure maps at the same point. -/
theorem native_comp (f : constantStructure S A ⟶ constantStructure S B)
    (g : constantStructure S B ⟶ constantStructure S C) (s : S) :
    native (f ≫ g) s = native f s ≫ native g s :=
  StructureMap.ext fun a x => congrFun (read_comp (f.onSort a) (g.onSort a) s) x

/-- Actual descent identifications therefore yield native isomorphisms. -/
def nativeIso (e : constantStructure S A ≅ constantStructure S B) (s : S) : A ≅ B where
  hom := native e.hom s
  inv := native e.inv s
  hom_inv_id := by rw [← native_comp, e.hom_inv_id, native_id]
  inv_hom_id := by rw [← native_comp, e.inv_hom_id, native_id]

end SHIGURE.ConstSplit
