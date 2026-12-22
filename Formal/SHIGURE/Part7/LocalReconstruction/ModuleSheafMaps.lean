import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTables

/-! # Graph comparisons of module sheaves (Theorem 22.2a)

## Implementation notes

At each open a comparison is exactly a mode 1 comparison. Its section
values commute with restriction. The diagonal and relation (22.1) act
separately at each open and preserve that extra equation.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory FunctionGraph ModuleGraphs

variable {X : Scheme.{u}} {A B C : Table X}

/-- The local comparison data and the equations on its unique outputs. -/
abbrev Hom (A B : Table X) := {f : Outputs A B // Preserves f}

/-- A comparison restricted to just one of the open-set tables. -/
def component (f : Hom A B) (U : X.Opens) : A.localData U ⟶ B.localData U :=
  ⟨f.val U, f.property.linear U⟩

/-- The diagonal at every open. -/
def identity (A : Table X) : Hom A A :=
  ⟨fun _ => ofFun id,
    ⟨fun U => (Local.identity (A.localData U)).property,
      by intro U V i x; simp only [value_ofFun, id_eq]⟩⟩

/-- Relational composition is performed at the same open throughout. -/
def compose (f : Hom A B) (g : Hom B C) : Hom A C :=
  ⟨fun U => (f.val U).comp (g.val U),
    ⟨fun U => (Local.compose (component f U) (component g U)).property,
      by
        intro U V i x
        simp only [value_comp]
        exact (congrArg (value (g.val U)) (f.property.natural i x)).trans
          (g.property.natural i (value (f.val V) x))⟩⟩

/-- Comparisons are determined by their pointwise outputs on all opens. -/
theorem ext_map {f g : Hom A B} (h : ∀ U x, value (f.val U) x = value (g.val U) x) :
    f = g :=
  Subtype.ext (funext fun U => FunctionGraph.ext (h U))

/-- A diagonal entry leaves the section unchanged. -/
theorem identity_apply (U : X.Opens) (x : A.carrier U) :
    value ((identity A).val U) x = x := value_ofFun id x

/-- The intermediate section in relation (22.1) is uniquely determined. -/
theorem compose_apply (f : Hom A B) (g : Hom B C) (U : X.Opens) (x : A.carrier U) :
    value ((compose f g).val U) x = value (g.val U) (value (f.val U) x) :=
  value_comp _ _ _

/-- All restriction-compatible collections of linear graphs form a category. -/
instance : Category.{u} (Table X) where
  Hom := Hom
  id := identity
  comp := compose
  id_comp f := ext_map fun U x => by rw [compose_apply, identity_apply]
  comp_id f := ext_map fun U x => by rw [compose_apply, identity_apply]
  assoc f g h := ext_map fun U x => by simp only [compose_apply]

/-- Composition in this category agrees with relational composition at
every possible pair of input and output sections. -/
theorem comp_graph (f : A ⟶ B) (g : B ⟶ C) (U : X.Opens) (x : A.carrier U) (z : C.carrier U) :
    ((f ≫ g).val U).graph () x z ↔
      ∃ y, (f.val U).graph () x y ∧ (g.val U).graph () y z :=
  MapTable.graph_comp _ _ _ _ _

/-- Evaluation on an open forgets the remaining section and restriction
tables, preserving every composable pair of comparisons. -/
def evaluate (U : X.Opens) : Table X ⥤ Local.{u,u} Γ(X, U) where
  obj A := A.localData U
  map f := component f U
  map_id _ := rfl
  map_comp _ _ := rfl

end SHIGURE.Reconstruction.ModuleSheaf
