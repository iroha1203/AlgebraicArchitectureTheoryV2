import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory
import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-! # The comparison groupoid of every finite composable chain

The nerve level is the core of the entire functor category on the finite
ordinal. Ordinary edges remain arbitrary arrows; only comparisons between
chains are invertible. All vertices and long edges have direct readout APIs.
-/

universe u v w z

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- Theorem 7.7: all n-step chains and every invertible natural comparison. -/
abbrev ChangeNerveGroupoid (C : Type u) [Category.{v} C] (n : ℕ) :=
  Core (ComposableArrows C n)

variable (C : Type u) [Category.{v} C]

/-- Evaluate any vertex, retaining the corresponding component of every comparison. -/
def changeNerveVertex (n : ℕ) (i : Fin (n + 1)) :
    ChangeNerveGroupoid C n ⥤ ModelGroupoid C where
  obj X := ⟨X.of.obj i⟩
  map f := ⟨f.iso.app i⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The source of an arbitrary-length composable chain. -/
def changeNerveSource (n : ℕ) : ChangeNerveGroupoid C n ⥤ ModelGroupoid C :=
  changeNerveVertex C n 0

/-- The target of an arbitrary-length composable chain. -/
def changeNerveTarget (n : ℕ) : ChangeNerveGroupoid C n ⥤ ModelGroupoid C :=
  changeNerveVertex C n (Fin.last n)

/-- The true Segal two-fiber retains an arbitrary specified intermediate isomorphism. -/
abbrev ChangeNervePair (n : ℕ) :=
  CategoryTheory.Limits.CategoricalPullback (target C) (changeNerveSource C (n + 1))

/-- Insert the original first edge and the specified gluing isomorphism before the tail. -/
def changeNerveGlueObj {n : ℕ} (X : ChangeNervePair C n) :
    ChangeNerveGroupoid C (n + 2) :=
  ⟨X.snd.of.precomp (X.fst.of.hom ≫ X.iso.hom.iso.hom)⟩

variable {C}

/-- Theorem 7.7 edge accessor. An ordinal inequality picks out the composite in the underlying
diagram, including the identity for equal indices. -/
def changeNerveEdge {n : ℕ} (X : ChangeNerveGroupoid C n)
    (i j : Fin (n + 1)) (h : i ≤ j) : X.of.obj i ⟶ X.of.obj j :=
  X.of.map (homOfLE h)

/-- Every comparison commutes with every long edge, not only adjacent edges. -/
theorem changeNerveEdge_comparison {n : ℕ} {X Y : ChangeNerveGroupoid C n}
    (f : X ⟶ Y) (i j : Fin (n + 1)) (h : i ≤ j) :
    changeNerveEdge X i j h ≫ (f.iso.app j).hom =
      (f.iso.app i).hom ≫ changeNerveEdge Y i j h :=
  f.iso.hom.naturality (homOfLE h)

/-- Identity long edges are the identity in the original semantic category. -/
@[simp] theorem changeNerveEdge_refl {n : ℕ} (X : ChangeNerveGroupoid C n)
    (i : Fin (n + 1)) : changeNerveEdge X i i le_rfl = 𝟙 _ :=
  X.of.map_id i

/-- Long edges compose using the original category composition. -/
theorem changeNerveEdge_comp {n : ℕ} (X : ChangeNerveGroupoid C n)
    (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k) :
    changeNerveEdge X i j hij ≫ changeNerveEdge X j k hjk =
      changeNerveEdge X i k (hij.trans hjk) :=
  (X.of.map_comp (homOfLE hij) (homOfLE hjk)).symm

variable {D : Type w} [Category.{z} D]

/-- Every actual semantic transport functor acts on the complete chain and its comparisons. -/
def changeNerveMap (F : C ⥤ D) (n : ℕ) :
    ChangeNerveGroupoid C n ⥤ ChangeNerveGroupoid D n :=
  (F.mapComposableArrows n).core

/-- The transported chain has the actual transported vertex objects. -/
@[simp] theorem changeNerveMap_obj_vertex (F : C ⥤ D) (n : ℕ)
    (X : ChangeNerveGroupoid C n) (i : Fin (n + 1)) :
    ((changeNerveMap F n).obj X).of.obj i = F.obj (X.of.obj i) := rfl

/-- The transported long edge is exactly the image of the original semantic map. -/
@[simp] theorem changeNerveMap_edge (F : C ⥤ D) {n : ℕ}
    (X : ChangeNerveGroupoid C n) (i j : Fin (n + 1)) (h : i ≤ j) :
    changeNerveEdge ((changeNerveMap F n).obj X) i j h =
      F.map (changeNerveEdge X i j h) := rfl

end SHIGURE.SemanticChanges
