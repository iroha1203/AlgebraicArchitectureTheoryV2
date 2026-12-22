import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialGraphs

/-! # Linear comparison tables on the original module sheaves

## Implementation notes

Theorem 22.2a(3) requires the full linear Hom. We test addition, scalar
multiplication and compatibility with restrictions on the original
sections. This recovers a module-sheaf map. A second graph records the
induced action on every test scheme, with the comparison equation checked
point by point. Invertibility and a choice of local trivializations play
no role in the reconstruction.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations

noncomputable section

variable {X Y : Scheme.{u}} {E F H : X.Modules}

/-- A family of section tables subject to the three raw conditions for linear
maps of module sheaves. -/
structure SectionGraph (E F : X.Modules) where
  /-- Arbitrary finite graph tests on sections of the original opens. -/
  table : MapTable (fun U : X.Opensᵒᵖ => E.val.obj U) (fun U => F.val.obj U)
  /-- The singleton output preserves sums. -/
  add (U : X.Opensᵒᵖ) (x y : E.val.obj U) :
    table.apply U (x + y) = table.apply U x + table.apply U y
  /-- Linearity uses all sections of the original structure sheaf. -/
  smul (U : X.Opensᵒᵖ) (r : X.presheaf.obj U) (x : E.val.obj U) :
    table.apply U (r • x) = r • table.apply U x
  /-- Taking output commutes with restriction of the sections. -/
  restrict {U V : X.Opensᵒᵖ} (i : U ⟶ V) (x : E.val.obj U) :
    table.apply V (E.val.map i x) = F.val.map i (table.apply U x)

namespace SectionGraph

/-- A map of the underlying section tables determines the linear graph. -/
@[ext] theorem ext {G K : SectionGraph E F} (h : G.table = K.table) : G = K := by
  cases G
  cases K
  cases h
  rfl

/-- Assemble the genuine sheaf-module morphism from the singleton readings. -/
def assemble (G : SectionGraph E F) : E ⟶ F where
  val :=
    { app U := ModuleCat.ofHom (X := E.val.obj U) (Y := F.val.obj U)
        { toFun := G.table.apply U
          map_add' := G.add U
          map_smul' := G.smul U }
      naturality i := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        exact G.restrict i }

/-- Read all the section tables of an arbitrary module-sheaf map. -/
def read (f : E ⟶ F) : SectionGraph E F where
  table := MapTable.read fun U x => f.val.app U x
  add U x y := by
    rw [MapTable.apply_read, MapTable.apply_read, MapTable.apply_read]
    exact map_add _ _ _
  smul U r x := by
    rw [MapTable.apply_read, MapTable.apply_read]
    exact (f.val.app U).hom.map_smul r x
  restrict i x := by
    rw [MapTable.apply_read, MapTable.apply_read]
    exact PresheafOfModules.naturality_apply f.val i x

/-- Simp cancels assembly of the section readings and leaves the module-sheaf morphism. -/
@[simp] theorem assemble_read (f : E ⟶ F) : (read f).assemble = f := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (read f).table.apply U x = _
  rw [read, MapTable.apply_read]

/-- Simp cancels reading after assembly and leaves the section graph on every open. -/
@[simp] theorem read_assemble (G : SectionGraph E F) : read G.assemble = G := by
  apply ext
  apply MapTable.ext
  intro U x
  rw [read, MapTable.apply_read]
  rfl

/-- All module-sheaf arrows and all compatible linear section tables. -/
def equiv (E F : X.Modules) : (E ⟶ F) ≃ SectionGraph E F where
  toFun := read
  invFun := assemble
  left_inv := assemble_read
  right_inv := read_assemble

end SectionGraph

/-- A comparison retains the linear tables on sections and all observations of
the induced map between the pulled-back modules. -/
structure Comparison (E F : X.Modules) where
  /-- Independently tested section graphs over each open. -/
  sections : SectionGraph E F
  /-- The full graph on all tests, including arbitrary nonaffine tests. -/
  points : Graph E F
  /-- Compatibility is the original action on each individual test point. -/
  action (T : Scheme.{u}) (g : T ⟶ X) (x : ModulePoint E g) :
    points.app T g x = x ≫ (Scheme.Modules.pullback g).map sections.assemble

namespace Comparison

/-- The linear map of module sheaves assembled from the comparison. -/
def assemble (G : Comparison E F) : E ⟶ F := G.sections.assemble

/-- Equality of the assembled arrows detects both kinds of graph tables. -/
@[ext] theorem ext {G K : Comparison E F} (h : G.assemble = K.assemble) : G = K := by
  have hs : G.sections = K.sections := (SectionGraph.equiv E F).symm.injective h
  have hp : G.points = K.points := by
    apply Graph.ext
    intro T g x
    rw [G.action, K.action, hs]
  cases G
  cases K
  cases hs
  cases hp
  rfl

/-- Retain all sections and test values of an arbitrary linear comparison. -/
def read (f : E ⟶ F) : Comparison E F where
  sections := SectionGraph.read f
  points := Graph.read (SheafNaturalMap.ofModuleHom f)
  action T g x := by rw [Graph.app_read, SheafNaturalMap.ofModuleHom_app, SectionGraph.assemble_read]

/-- Simp cancels assembly of the comparison readings and leaves the module-sheaf morphism. -/
@[simp] theorem assemble_read (f : E ⟶ F) : (read f).assemble = f :=
  SectionGraph.assemble_read f

/-- Simp cancels reading after assembly and leaves the comparison with its point tables. -/
@[simp] theorem read_assemble (G : Comparison E F) : read G.assemble = G :=
  ext (assemble_read _)

/-- Theorem 22.2a(3). The comparison class consists exactly of the entire linear Hom. -/
def equiv (E F : X.Modules) : (E ⟶ F) ≃ Comparison E F where
  toFun := read
  invFun := assemble
  left_inv := assemble_read
  right_inv := read_assemble

/-- Composition of the comparison tables is relational composition on each test. -/
theorem points_comp (G : Comparison E F) (K : Comparison F H) :
    (read (G.assemble ≫ K.assemble)).points = G.points.comp K.points := by
  apply (Graph.equiv _ _).symm.injective
  rw [← read_assemble G, ← read_assemble K, assemble_read, assemble_read]
  change (Graph.read _).natural = (Graph.comp (Graph.read _) (Graph.read _)).natural
  rw [Graph.natural_comp, Graph.natural_read, Graph.natural_read, Graph.natural_read,
    SheafNaturalMap.ofModuleHom_comp]

/-- Pulling back the module comparison agrees with transport of its graph values. -/
theorem points_pullback (G : Comparison E F) (f : Y ⟶ X) :
    (read ((Scheme.Modules.pullback f).map G.assemble)).points = G.points.pullback f := by
  rw [← read_assemble G, assemble_read]
  apply (Graph.equiv _ _).symm.injective
  change (Graph.read _).natural = ((Graph.read _).pullback f).natural
  rw [Graph.natural_pullback, Graph.natural_read, Graph.natural_read,
    SheafNaturalMap.ofModuleHom_pullback]

end Comparison

end

end SHIGURE.Reconstruction.SheafPolynomial
