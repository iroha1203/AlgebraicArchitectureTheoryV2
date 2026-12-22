import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables
import Formal.SHIGURE.Part2.Realizations.PositiveSheaves

/-! # Natural graphs in the sheaf presentation (Theorem 22.2a, mode 2)

## Implementation notes

A single query type includes the test object, its input section and a
candidate output. Finite subsets can involve different tests. Compatibility
of the answers and unique existence of outputs are provided by the primitive
graph presentation of Construction 22.1. The additional equations compare
those outputs with restrictions. No component has to be invertible or a
constant function on a splitting cover.

The object and morphism universes of the site are independent of the
universe of sections. This permits the relative big Zariski site of Chapter 4.
-/

namespace SHIGURE.Reconstruction

open CategoryTheory Opposite

universe u v w

noncomputable section

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}

/-- All finite parts of a section graph with its transport equations. -/
abbrev SheafGraph (F G : Sheaf J (Type u)) :=
  {d : MapTable F.val.obj G.val.obj //
    ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (x : F.val.obj U),
      d.apply V (F.val.map f x) = G.val.map f (d.apply U x)}

namespace SheafGraph

variable {F G H : Sheaf J (Type u)}

/-- The singleton output at a given test and input. -/
def value (d : SheafGraph F G) (U : Cᵒᵖ) : F.val.obj U → G.val.obj U :=
  d.val.apply U

/-- The whole graph, including nonmembership, is determined by the output. -/
theorem mem_iff (d : SheafGraph F G) (U : Cᵒᵖ) (x : F.val.obj U) (y : G.val.obj U) :
    d.val.graph U x y ↔ value d U x = y :=
  d.val.graph_iff U x y

/-- The table equations imply naturality of the extracted values. -/
theorem naturality (d : SheafGraph F G) {U V : Cᵒᵖ} (f : U ⟶ V) (x : F.val.obj U) :
    value d V (F.val.map f x) = G.val.map f (value d U x) :=
  d.property f x

/-- Read every finite portion of a sheaf morphism. -/
def read (f : F ⟶ G) : SheafGraph F G :=
  ⟨MapTable.read (fun U => f.val.app U), by
    intro U V i x
    rw [MapTable.apply_read, MapTable.apply_read]
    exact FunctorToTypes.naturality _ _ f.val i x⟩

/-- The natural output functions are the components of a sheaf morphism. -/
def assemble (d : SheafGraph F G) : F ⟶ G :=
  ⟨{ app := fun U => ↾value d U
     naturality := by
       intro U V i
       ext x : 1
       exact naturality d i x }⟩

/-- The assembled morphism uses the given singleton answers. -/
theorem assemble_app (d : SheafGraph F G) (U : Cᵒᵖ) (x : F.val.obj U) :
    (assemble d).val.app U x = value d U x := rfl

/-- Simplify `value (read f) U x` to the component `f.val.app U x`. -/
@[simp] theorem value_read (f : F ⟶ G) (U : Cᵒᵖ) (x : F.val.obj U) :
    value (read f) U x = f.val.app U x :=
  MapTable.apply_read _ _ _

/-- Singleton outputs determine the natural graph on arbitrary finite supports. -/
theorem ext {d e : SheafGraph F G} (h : ∀ U x, value d U x = value e U x) : d = e :=
  Subtype.ext (MapTable.ext h)

/-- Simplify `read (assemble d)` to the original graph `d`. -/
@[simp] theorem read_assemble (d : SheafGraph F G) : read (assemble d) = d :=
  ext fun U x => value_read _ U x

/-- Theorem 22.2a. Simplify `assemble (read f)` to the sheaf morphism `f`. -/
@[simp] theorem assemble_read (f : F ⟶ G) : assemble (read f) = f := by
  apply Sheaf.Hom.ext
  apply NatTrans.ext
  funext U
  ext x : 1
  exact value_read f U x

/-- The natural graphs recover all arrows on the two given carriers. -/
def equiv (F G : Sheaf J (Type u)) : (F ⟶ G) ≃ SheafGraph F G :=
  ⟨read, assemble, assemble_read, read_assemble⟩

/-- The identity graph tests literal equality of sections at the same test object. -/
theorem mem_id_iff (F : Sheaf J (Type u)) (U : Cᵒᵖ) (x y : F.val.obj U) :
    (read (𝟙 F)).val.graph U x y ↔ x = y := by
  rw [mem_iff, value_read]
  rfl

/-- The composite is formed by actual relational composition of the primitive graphs. -/
def comp (d : SheafGraph F G) (e : SheafGraph G H) : SheafGraph F H :=
  ⟨d.val.comp e.val, by
    intro U V f x
    rw [MapTable.apply_comp, MapTable.apply_comp, d.property, e.property]⟩

/-- Composition searches the intermediate carrier at the specified test. -/
theorem mem_comp_iff (d : SheafGraph F G) (e : SheafGraph G H)
    (U : Cᵒᵖ) (x : F.val.obj U) (z : H.val.obj U) :
    (comp d e).val.graph U x z ↔ ∃ y, d.val.graph U x y ∧ e.val.graph U y z :=
  d.val.graph_comp e.val U x z

/-- The sectionwise value of the relational composite. -/
theorem value_comp (d : SheafGraph F G) (e : SheafGraph G H) (U : Cᵒᵖ) (x : F.val.obj U) :
    value (comp d e) U x = value e U (value d U x) :=
  MapTable.apply_comp _ _ _ _

/-- The categorical composition agrees with the primitive graph operation. -/
theorem read_comp (f : F ⟶ G) (g : G ⟶ H) :
    read (f ≫ g) = comp (read f) (read g) := by
  apply ext
  intro U x
  rw [value_comp, value_read, value_read, value_read]
  rfl

/-- Assembly takes the relational composite to composition of actual sheaf morphisms. -/
theorem assemble_comp (d : SheafGraph F G) (e : SheafGraph G H) :
    assemble (comp d e) = assemble d ≫ assemble e := by
  apply (equiv _ _).injective
  change read _ = read _
  rw [read_comp, read_assemble, read_assemble, read_assemble]

end SheafGraph

end

end SHIGURE.Reconstruction
