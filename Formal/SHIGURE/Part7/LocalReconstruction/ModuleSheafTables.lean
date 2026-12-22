import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphMaps
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Section and restriction tables for module sheaves (Theorem 22.2a)

## Implementation notes

Each open carries the module operation graphs of mode 1. Every inclusion
has a further graph whose scalar equation uses restriction in the structure
sheaf. Gluing quantifies over every family of opens, including the empty
family. All these tests refer to the unique outputs of finite tables.
No scheme module, choice of cover or local frame is supplied to a table.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FunctionGraph ModuleGraphs

/-- The primitive carrier and restriction data, with all pointwise checks. -/
structure Table (X : Scheme.{u}) where
  /-- The set of sections on an open. -/
  carrier : X.Opens → Type u
  /-- Zero, addition and the action of local functions. -/
  ops (U : X.Opens) : Data Γ(X, U) (carrier U)
  /-- The primitive module equations at each open. -/
  valid (U : X.Opens) : Data.Valid (ops U)
  /-- The graph of restriction along each inclusion. -/
  res {U V : X.Opens} (i : U ⟶ V) : FunctionGraph (carrier V) (carrier U)
  /-- Restriction preserves addition. -/
  add {U V : X.Opens} (i : U ⟶ V) (x y : carrier V) :
    value (res i) (Data.add (ops V) x y) =
      Data.add (ops U) (value (res i) x) (value (res i) y)
  /-- Coefficients restrict along with sections. -/
  smul {U V : X.Opens} (i : U ⟶ V) (r : Γ(X, V)) (x : carrier V) :
    value (res i) (Data.smul (ops V) r x) =
      Data.smul (ops U) (X.presheaf.map i.op r) (value (res i) x)
  /-- Restriction to the same open. -/
  identity (U : X.Opens) (x : carrier U) : value (res (𝟙 U)) x = x
  /-- Restriction in two steps. -/
  compose {U V W : X.Opens} (i : U ⟶ V) (j : V ⟶ W) (x : carrier W) :
    value (res (i ≫ j)) x = value (res i) (value (res j) x)
  /-- Matching sections glue uniquely on the union. -/
  glue ⦃ι : Type u⦄ (U : ι → X.Opens) (s : ∀ i, carrier (U i)) :
    (∀ i j, value (res (Opens.infLELeft (U i) (U j))) (s i) =
      value (res (Opens.infLERight (U i) (U j))) (s j)) →
    ∃! x : carrier (iSup U), ∀ i, value (res (Opens.leSupr U i)) x = s i

variable {X : Scheme.{u}}

/-- The finite tables on a specified open, as a mode 1 module table. -/
def Table.localData (A : Table X) (U : X.Opens) : Local.{u,u} Γ(X, U) :=
  ⟨A.carrier U, A.ops U, A.valid U⟩

/-- The primitive arrow queries are all the graph entries on all opens. -/
abbrev Outputs (A B : Table X) := ∀ U, FunctionGraph (A.carrier U) (B.carrier U)

/-- A proposed collection of outputs has to commute with every restriction. -/
def Commutes {A B : Table X} (f : Outputs A B) : Prop :=
  ∀ ⦃U V : X.Opens⦄ (i : U ⟶ V) (x : A.carrier V),
    value (f U) (value (A.res i) x) = value (B.res i) (value (f V) x)

/-- The tests on a map of tables allow all linear maps, including zero. -/
structure Preserves {A B : Table X} (f : Outputs A B) : Prop where
  /-- The tests on each open are the additive and scalar equations of mode 1. -/
  linear (U : X.Opens) : Local.Preserves (A.localData U) (B.localData U) (f U)
  /-- The unique outputs are natural in the open set. -/
  natural : Commutes f

/-- Sections with the commutative ring of local functions as scalar ring. -/
def sections (M : X.Modules) (U : X.Opens) : ModuleCat.{u} Γ(X, U) :=
  M.val.obj (op U)

/-- Read the sections and restrictions of an arbitrary module sheaf. -/
def read (M : X.Modules) : Table X where
  carrier U := Γ(M, U)
  ops U := Data.read (sections M U)
  valid U := Data.valid_read (sections M U)
  res i := ofFun (M.presheaf.map i.op)
  add {U V} i x y := by
    simp only [value_ofFun]
    exact (congrArg (fun z : sections M V => M.val.map i.op z)
      (Data.read_add (sections M V) x y)).trans
        (((M.val.map i.op).hom.map_add x y).trans
          (Data.read_add (sections M U) (M.val.map i.op x) (M.val.map i.op y)).symm)
  smul {U V} i r x := by
    simp only [value_ofFun]
    exact (congrArg (fun z : sections M V => M.val.map i.op z)
      (Data.read_smul (sections M V) r x)).trans
        ((M.map_smul i r x).trans
          (Data.read_smul (sections M U) (X.presheaf.map i.op r) (M.val.map i.op x)).symm)
  identity U x := by
    rw [value_ofFun, op_id, M.presheaf.map_id]
    rfl
  compose i j x := by
    simp only [value_ofFun]
    exact M.val.map_comp_apply j.op i.op x
  glue {_} U s h := by
    have c : M.presheaf.IsCompatible U s := by
      intro i j
      simpa only [value_ofFun] using h i j
    obtain ⟨x, hx, uniq⟩ := M.isSheaf.isSheafUniqueGluing U s c
    refine ⟨x, fun i => (value_ofFun _ _).trans (hx i), ?_⟩
    exact fun y hy => uniq y fun i => (value_ofFun _ _).symm.trans (hy i)

end SHIGURE.Reconstruction.ModuleSheaf
