import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveBase
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-! # The simplicial comparison groupoid of semantic changes

Theorem 7.7 is represented by a genuine `SimplicialObject Cat`: every monotone
map acts by precomposition on the entire core of the functor category.

## Implementation notes

The levels retain natural isomorphisms between chains, including every vertex
component. Taking the ordinary set-valued nerve would discard these comparisons.
The simplex category acts through its standard finite-ordinal categories; this
also makes all simplicial identities consequences of the actual functor laws.
The object and morphism universe levels of the semantic category are independent.
-/

universe u v

namespace SHIGURE.SemanticChanges

open CategoryTheory Opposite Simplicial

variable (C : Type u) [Category.{v} C]

/-- Theorem 7.7: arbitrary monotone reindexing acts on chains and all their comparisons. -/
def changeNerveSimplexMap {m n : SimplexCategory} (θ : m ⟶ n) :
    ChangeNerveGroupoid C n.len ⥤ ChangeNerveGroupoid C m.len :=
  (ComposableArrows.whiskerLeftFunctor (SimplexCategory.toCat.map θ).toFunctor).core

/-- Theorem 7.7: the core of every finite chain category forms a simplicial category. -/
def changeNerve : SimplicialObject Cat.{v, max u v} where
  obj Δ := Cat.of (ChangeNerveGroupoid C Δ.unop.len)
  map θ := (changeNerveSimplexMap C θ.unop).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Readout API for the levels of the actual simplicial object. -/
@[simp] theorem changeNerve_obj (n : ℕ) :
    (changeNerve C).obj (op (SimplexCategory.mk n)) =
      Cat.of (ChangeNerveGroupoid C n) := rfl

/-- The face functor is the corresponding map of the actual simplicial object. -/
def changeNerveFace {n : ℕ} (i : Fin (n + 2)) :
    ChangeNerveGroupoid C (n + 1) ⥤ ChangeNerveGroupoid C n :=
  ((changeNerve C).δ i).toFunctor

/-- The degeneracy functor is the corresponding map of the actual simplicial object. -/
def changeNerveDegeneracy {n : ℕ} (i : Fin (n + 1)) :
    ChangeNerveGroupoid C n ⥤ ChangeNerveGroupoid C (n + 1) :=
  ((changeNerve C).σ i).toFunctor

/-- Identity reindexing preserves the entire comparison groupoid. -/
@[simp] theorem changeNerveSimplexMap_id (n : SimplexCategory) :
    changeNerveSimplexMap C (𝟙 n) = 𝟭 (ChangeNerveGroupoid C n.len) := rfl

/-- Reindexing is contravariantly compatible with arbitrary simplex composition. -/
theorem changeNerveSimplexMap_comp {l m n : SimplexCategory}
    (θ : l ⟶ m) (φ : m ⟶ n) :
    changeNerveSimplexMap C (θ ≫ φ) =
      changeNerveSimplexMap C φ ⋙ changeNerveSimplexMap C θ := rfl

/-- Reindexing retains exactly the objects at the specified ordinal vertices. -/
@[simp] theorem changeNerveSimplexMap_obj_vertex {m n : SimplexCategory} (θ : m ⟶ n)
    (X : ChangeNerveGroupoid C n.len) (i : Fin (m.len + 1)) :
    ((changeNerveSimplexMap C θ).obj X).of.obj i = X.of.obj (θ.toOrderHom i) := rfl

/-- Reindexing retains the actual comparison component at every specified vertex. -/
@[simp] theorem changeNerveSimplexMap_map_component {m n : SimplexCategory} (θ : m ⟶ n)
    {X Y : ChangeNerveGroupoid C n.len} (f : X ⟶ Y) (i : Fin (m.len + 1)) :
    (((changeNerveSimplexMap C θ).map f).iso.app i).hom =
      (f.iso.app (θ.toOrderHom i)).hom := rfl

/-- Reindexing retains arbitrary long edges, so ordinary edges need not be invertible. -/
@[simp] theorem changeNerveSimplexMap_edge {m n : SimplexCategory} (θ : m ⟶ n)
    (X : ChangeNerveGroupoid C n.len) (i j : Fin (m.len + 1)) (h : i ≤ j) :
    changeNerveEdge ((changeNerveSimplexMap C θ).obj X) i j h =
      changeNerveEdge X (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom.monotone h) := rfl

/-- A face removes the selected vertex; the formula includes both end faces. -/
@[simp] theorem changeNerveFace_obj_vertex {n : ℕ} (i : Fin (n + 2))
    (X : ChangeNerveGroupoid C (n + 1)) (j : Fin (n + 1)) :
    ((changeNerveFace C i).obj X).of.obj j = X.of.obj (i.succAbove j) := rfl

/-- A face retains exactly the comparison components at its remaining vertices. -/
@[simp] theorem changeNerveFace_map_component {n : ℕ} (i : Fin (n + 2))
    {X Y : ChangeNerveGroupoid C (n + 1)} (f : X ⟶ Y) (j : Fin (n + 1)) :
    (((changeNerveFace C i).map f).iso.app j).hom =
      (f.iso.app (i.succAbove j)).hom := rfl

/-- A face reads the original edge between the remaining vertices. -/
@[simp] theorem changeNerveFace_edge {n : ℕ} (i : Fin (n + 2))
    (X : ChangeNerveGroupoid C (n + 1)) (j k : Fin (n + 1)) (h : j ≤ k) :
    changeNerveEdge ((changeNerveFace C i).obj X) j k h =
      changeNerveEdge X (i.succAbove j) (i.succAbove k)
        ((Fin.succAboveOrderEmb i).monotone h) := rfl

/-- When a face crosses the removed vertex, its edge is the composite through that
vertex. In particular this computes the adjacent composite of every internal face. -/
theorem changeNerveFace_edge_comp {n : ℕ} (i : Fin (n + 2))
    (X : ChangeNerveGroupoid C (n + 1)) (j k : Fin (n + 1)) (h : j ≤ k)
    (hji : i.succAbove j ≤ i) (hik : i ≤ i.succAbove k) :
    changeNerveEdge ((changeNerveFace C i).obj X) j k h =
      changeNerveEdge X (i.succAbove j) i hji ≫
        changeNerveEdge X i (i.succAbove k) hik :=
  (changeNerveEdge_comp X _ _ _ hji hik).symm

/-- Theorem 7.7 face rule. Skipping vertex zero shifts every surviving index by one when reading the
shortened chain. -/
@[simp] theorem changeNerveFace_zero_obj_vertex {n : ℕ}
    (X : ChangeNerveGroupoid C (n + 1)) (j : Fin (n + 1)) :
    ((changeNerveFace C 0).obj X).of.obj j = X.of.obj j.succ := rfl

/-- Theorem 7.7 face rule. Skipping the final vertex uses the initial segment inclusion, so the
remaining indices keep their values. -/
@[simp] theorem changeNerveFace_last_obj_vertex {n : ℕ}
    (X : ChangeNerveGroupoid C (n + 1)) (j : Fin (n + 1)) :
    ((changeNerveFace C (Fin.last (n + 1))).obj X).of.obj j = X.of.obj j.castSucc := by
  rw [changeNerveFace_obj_vertex, Fin.succAbove_last_apply]

/-- Theorem 7.7 degeneracy rule. The ordinal surjection identifies adjacent indices at the insertion
site, giving the endpoints of the new identity. -/
@[simp] theorem changeNerveDegeneracy_obj_vertex {n : ℕ} (i : Fin (n + 1))
    (X : ChangeNerveGroupoid C n) (j : Fin (n + 2)) :
    ((changeNerveDegeneracy C i).obj X).of.obj j = X.of.obj (i.predAbove j) := rfl

/-- A degeneracy duplicates the actual component of each comparison. -/
@[simp] theorem changeNerveDegeneracy_map_component {n : ℕ} (i : Fin (n + 1))
    {X Y : ChangeNerveGroupoid C n} (f : X ⟶ Y) (j : Fin (n + 2)) :
    (((changeNerveDegeneracy C i).map f).iso.app j).hom =
      (f.iso.app (i.predAbove j)).hom := rfl

/-- Degeneracy long edges are the original edges after collapsing the duplicate. -/
@[simp] theorem changeNerveDegeneracy_edge {n : ℕ} (i : Fin (n + 1))
    (X : ChangeNerveGroupoid C n) (j k : Fin (n + 2)) (h : j ≤ k) :
    changeNerveEdge ((changeNerveDegeneracy C i).obj X) j k h =
      changeNerveEdge X (i.predAbove j) (i.predAbove k)
        (i.predAboveOrderHom.monotone h) := rfl

/-- The duplicated vertices of a degeneracy have the same semantic object. -/
theorem changeNerveDegeneracy_duplicate {n : ℕ} (i : Fin (n + 1))
    (X : ChangeNerveGroupoid C n) :
    ((changeNerveDegeneracy C i).obj X).of.obj i.castSucc =
      ((changeNerveDegeneracy C i).obj X).of.obj i.succ := by
  simp only [changeNerveDegeneracy_obj_vertex, Fin.predAbove_castSucc_self,
    Fin.predAbove_succ_self]

/-- A functor sends the unique ordinal arrow between equal vertices to the
corresponding identity transport. -/
private theorem map_homOfLE_eqToHom {n : ℕ} (F : Fin (n + 1) ⥤ C)
    {a b : Fin (n + 1)} (h : a ≤ b) (e : a = b) :
    F.map (homOfLE h) = eqToHom (congrArg F.obj e) := by
  cases e
  exact F.map_id a

/-- The inserted edge is the identity, expressed with the equality of its duplicated
endpoint objects so the statement is an ordinary typed morphism equality. -/
theorem changeNerveDegeneracy_inserted_identity {n : ℕ} (i : Fin (n + 1))
    (X : ChangeNerveGroupoid C n) :
    changeNerveEdge ((changeNerveDegeneracy C i).obj X) i.castSucc i.succ
      (Fin.castSucc_le_succ i) = eqToHom (changeNerveDegeneracy_duplicate C i X) := by
  change X.of.map (homOfLE (i.predAboveOrderHom.monotone
    (Fin.castSucc_le_succ i))) = _
  have e : i.predAbove i.castSucc = i.predAbove i.succ := by
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  exact map_homOfLE_eqToHom C X.of _ e

/-- Distant face operations commute on all objects and all comparisons. -/
theorem changeNerveFace_comp_face {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    changeNerveFace C j.succ ⋙ changeNerveFace C i =
      changeNerveFace C i.castSucc ⋙ changeNerveFace C j :=
  congrArg Cat.Hom.toFunctor ((changeNerve C).δ_comp_δ h)

/-- The first mixed simplicial relation, including every comparison. -/
theorem changeNerveDegeneracy_comp_face_of_le {n : ℕ}
    {i : Fin (n + 2)} {j : Fin (n + 1)} (h : i ≤ j.castSucc) :
    changeNerveDegeneracy C j.succ ⋙ changeNerveFace C i.castSucc =
      changeNerveFace C i ⋙ changeNerveDegeneracy C j :=
  congrArg Cat.Hom.toFunctor ((changeNerve C).δ_comp_σ_of_le h)

/-- Removing the first duplicate after insertion is the identity functor. -/
theorem changeNerveDegeneracy_comp_face_self {n : ℕ} (i : Fin (n + 1)) :
    changeNerveDegeneracy C i ⋙ changeNerveFace C i.castSucc = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor ((changeNerve C).δ_comp_σ_self (i := i))

/-- Removing the second duplicate after insertion is the identity functor. -/
theorem changeNerveDegeneracy_comp_face_succ {n : ℕ} (i : Fin (n + 1)) :
    changeNerveDegeneracy C i ⋙ changeNerveFace C i.succ = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor ((changeNerve C).δ_comp_σ_succ (i := i))

/-- The second mixed simplicial relation, including every comparison. -/
theorem changeNerveDegeneracy_comp_face_of_gt {n : ℕ}
    {i : Fin (n + 2)} {j : Fin (n + 1)} (h : j.castSucc < i) :
    changeNerveDegeneracy C j.castSucc ⋙ changeNerveFace C i.succ =
      changeNerveFace C i ⋙ changeNerveDegeneracy C j :=
  congrArg Cat.Hom.toFunctor ((changeNerve C).δ_comp_σ_of_gt h)

/-- Duplicate-vertex operations satisfy the final simplicial relation. -/
theorem changeNerveDegeneracy_comp_degeneracy {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    changeNerveDegeneracy C j ⋙ changeNerveDegeneracy C i.castSucc =
      changeNerveDegeneracy C i ⋙ changeNerveDegeneracy C j.succ :=
  congrArg Cat.Hom.toFunctor ((changeNerve C).σ_comp_σ h)

end SHIGURE.SemanticChanges
