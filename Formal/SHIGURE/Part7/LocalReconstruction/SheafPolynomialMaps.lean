import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialModels
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialComparisons

/-! # Linear comparison graphs between locally free polynomial models

## Implementation notes

All primitive preservation conditions are tested on assignments of points,
using the given comparison graphs. Their section readings recover linear
maps of the actual module sheaves. Identity and composition are obtained by
reading the sheaf maps. On the graph tables this is precisely the diagonal
and the existential composition of formula (22.1).
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations

noncomputable section

variable {X : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {A B C : ModelTable X T}

/-- One full linear comparison per original sort, allowing the endpoint ranks to differ. -/
abbrev Components (A B : ModelTable X T) :=
  ∀ s, Comparison (A.data.carrier s) (B.data.carrier s)

namespace Components

/-- The singleton outputs on the original module points at a given test. -/
def app (F : Components A B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    ∀ s, (A.data.evaluate Y g).carrier s → (B.data.evaluate Y g).carrier s :=
  fun s => (F s).points.app Y g

/-- The section graphs assemble to the original typed module maps. -/
def assemble (F : Components A B) :
    LocallyFreePolynomialModels.CarrierMaps A.assemble B.assemble :=
  fun s => (F s).assemble

/-- All point readings are precisely the evaluations of the assembled linear maps. -/
theorem app_eq (F : Components A B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    F.app Y g = F.assemble.eval Y g := by
  funext s x
  exact (F s).action Y g x

/-- Reading a family of sheaf maps at every sort recovers its action on all test points. -/
theorem app_read (H : LocallyFreePolynomialModels.CarrierMaps A.assemble B.assemble)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    app (A := A) (B := B) (fun s => Comparison.read (H s)) Y g = H.eval Y g := by
  funext s x
  exact Graph.app_read (SheafNaturalMap.ofModuleHom (H s)) Y g x

end Components

/-- Every linear family satisfying the original typed preservation tests. -/
@[ext] structure Hom (A B : ModelTable X T) where
  /-- Independently supplied graph comparisons at all sorts. -/
  maps : Components A B
  /-- Every total output is preserved on every test. -/
  total_comm (Y : Scheme.{u}) (g : Y ⟶ X) (f : T.signature.Total)
      (xs : Assignment (A.data.evaluate Y g).carrier (T.signature.totalArity f).inputs) :
    maps.app Y g _ ((A.data.evaluate Y g).total f xs) =
      (B.data.evaluate Y g).total f (xs.map (maps.app Y g))
  /-- All marked quantities have the same comparison, including nullary ones. -/
  quantity_comm (Y : Scheme.{u}) (g : Y ⟶ X) (q : T.signature.Quantity)
      (xs : Assignment (A.data.evaluate Y g).carrier (T.signature.quantityArity q).inputs) :
    maps.app Y g _ ((A.data.evaluate Y g).quantity q xs) =
      (B.data.evaluate Y g).quantity q (xs.map (maps.app Y g))

namespace Hom

/-- Assemble all section maps, with preservation deduced from their point graphs. -/
def assemble (F : Hom A B) : A.assemble ⟶ B.assemble where
  onSort := F.maps.assemble
  total_comm Y g f xs := by
    have e := F.total_comm Y g f xs
    rw [Components.app_eq] at e
    exact e
  quantity_comm Y g q xs := by
    have e := F.quantity_comm Y g q xs
    rw [Components.app_eq] at e
    exact e

/-- Read the entire family of sheaf homomorphisms as section and point graphs. -/
def read (H : A.assemble ⟶ B.assemble) : Hom A B where
  maps s := Comparison.read (H.onSort s)
  total_comm Y g f xs := by
    rw [Components.app_read]
    exact H.total_comm Y g f xs
  quantity_comm Y g q xs := by
    rw [Components.app_read]
    exact H.quantity_comm Y g q xs

/-- Simp cancels assembly after reading and leaves the original module-sheaf comparison. -/
@[simp] theorem assemble_read (H : A.assemble ⟶ B.assemble) : (read H).assemble = H :=
  LocallyFreePolynomialModels.Hom.ext (funext fun s => Comparison.assemble_read (H.onSort s))

/-- Simp cancels reading after assembly and leaves the local comparison on sections and points. -/
@[simp] theorem read_assemble (F : Hom A B) : read F.assemble = F :=
  Hom.ext (funext fun s => Comparison.read_assemble (F.maps s))

/-- Theorem 22.2a(3). The complete comparison classes are in bijection. -/
def equiv (A B : ModelTable X T) : Hom A B ≃ (A.assemble ⟶ B.assemble) where
  toFun := assemble
  invFun := read
  left_inv := read_assemble
  right_inv := assemble_read

/-- The comparison action on a native Part 1 test model is the given singleton reading. -/
theorem evaluate (F : Hom A B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    (F.assemble.toNativeModelHom Y g).hom.onSort = F.maps.app Y g :=
  (F.maps.app_eq Y g).symm

/-- The local identity consists of the graphs of the actual identity maps. -/
def identity (A : ModelTable X T) : Hom A A := read (𝟙 A.assemble)

/-- Compose by reading the actual linear composite at each sort. -/
def comp (F : Hom A B) (G : Hom B C) : Hom A C := read (F.assemble ≫ G.assemble)

/-- Simp reduces assembly of a local identity to the identity in Part 3. -/
@[simp] theorem assemble_identity (A : ModelTable X T) : (identity A).assemble = 𝟙 A.assemble :=
  assemble_read _

/-- Simp moves assembly inside composition, yielding the composite in Part 3. -/
@[simp] theorem assemble_comp (F : Hom A B) (G : Hom B C) :
    (F.comp G).assemble = F.assemble ≫ G.assemble := assemble_read _

/-- The local identity is the diagonal relation at every test scheme. -/
theorem graph_identity (A : ModelTable X T) (s : T.signature.SortType)
    (a : Test X) (x y : ModulePoint (A.data.carrier s) a.2) :
    ((identity A).maps s).points.table.graph a x y ↔ x = y := by
  rw [MapTable.graph_iff]
  change (Graph.read (SheafNaturalMap.ofModuleHom (𝟙 _))).app a.1 a.2 x = y ↔ _
  rw [Graph.app_read, SheafNaturalMap.ofModuleHom_app, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- Composition acts on all the point tables by the existential rule (22.1). -/
theorem graph_comp (F : Hom A B) (G : Hom B C) (s : T.signature.SortType)
    (a : Test X) (x : ModulePoint (A.data.carrier s) a.2)
    (z : ModulePoint (C.data.carrier s) a.2) :
    ((F.comp G).maps s).points.table.graph a x z ↔
      ∃ y, (F.maps s).points.table.graph a x y ∧ (G.maps s).points.table.graph a y z := by
  have e : ((F.comp G).maps s).points = (F.maps s).points.comp (G.maps s).points :=
    Comparison.points_comp (F.maps s) (G.maps s)
  rw [e]
  exact MapTable.graph_comp (F.maps s).points.table (G.maps s).points.table a x z

end Hom

/-- Local comparison category with all typed linear families between arbitrary ranks. -/
instance modelTableCategory : Category (ModelTable X T) where
  Hom := Hom
  id := Hom.identity
  comp := Hom.comp
  id_comp F := by
    apply (Hom.equiv _ _).injective
    change (Hom.comp (Hom.identity _) F).assemble = F.assemble
    rw [Hom.assemble_comp, Hom.assemble_identity, Category.id_comp]
  comp_id F := by
    apply (Hom.equiv _ _).injective
    change (F.comp (Hom.identity _)).assemble = F.assemble
    rw [Hom.assemble_comp, Hom.assemble_identity, Category.comp_id]
  assoc F G H := by
    apply (Hom.equiv _ _).injective
    change ((F.comp G).comp H).assemble = (F.comp (G.comp H)).assemble
    simp only [Hom.assemble_comp, Category.assoc]

/-- The assembly functor on all objects and comparisons. -/
def assembly (X : Scheme.{u}) (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    ModelTable X T ⥤ LocallyFreePolynomialModels X T where
  obj := assemble
  map F := Hom.assemble F
  map_id := Hom.assemble_identity
  map_comp := Hom.assemble_comp

/-- The original section and test tables are jointly determined by the assembled comparison. -/
theorem assembly_injective :
    Function.Injective ((assembly X T).map (X := A) (Y := B)) :=
  (Hom.equiv A B).injective

end

end SHIGURE.Reconstruction.SheafPolynomial.ModelTable
