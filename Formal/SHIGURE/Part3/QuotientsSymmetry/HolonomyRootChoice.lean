import Formal.SHIGURE.Part3.QuotientsSymmetry.HolonomyLifts

/-! # Normalized root paths for a reversible protocol (Chapter 9.4)

## Implementation notes

The root choices before (9.8) use weak components of the named graph. We take the quotient
of vertices by existence of a morphism in the presented groupoid so that a
component equality supplies a path of exactly the type used by `Roots`.
The two quotient functors identify this relation with existence of a path
in the symmetrified quiver, independently of the path laws.

Choosing a representative per class works even if there are no vertices.
A spanning forest would introduce extra data beyond the paths needed in
(9.8). We choose paths directly and use the identity at each root, where
arbitrary choice could select a nontrivial loop.
-/

namespace SHIGURE.Holonomy

open CategoryTheory hiding Quotient

universe u v

variable {V : Type u} [Quiver.{v} V] (R : Law V)

/-- The component relation of Definition 9.10 uses only the graph and its
path laws. The groupoid operations give the three equivalence laws. -/
def componentSetoid : Setoid V where
  r x y := Nonempty (Path R x y)
  iseqv := {
    refl := fun x => ⟨𝟙 (vertex R x)⟩
    symm := fun ⟨p⟩ => ⟨Groupoid.inv p⟩
    trans := fun ⟨p⟩ ⟨q⟩ => ⟨p ≫ q⟩ }

/-- API for `componentSetoid` in Definition 9.10. Equality of classes
provides precisely the existence needed to select a connecting path. -/
theorem component_eq_iff_nonempty_path (x y : V) :
    Quotient.mk (componentSetoid R) x = Quotient.mk (componentSetoid R) y ↔
      Nonempty (Path R x y) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- In the construction before (9.8), the labels of `componentSetoid` are exactly the weak
components of the original graph. Both free reduction and the given laws
identify parallel paths, so each quotient path has a signed representative. -/
theorem component_eq_iff_signed_path (x y : V) :
    Quotient.mk (componentSetoid R) x = Quotient.mk (componentSetoid R) y ↔
      Nonempty (@Quiver.Path (Quiver.Symmetrify V) _ x y) := by
  refine (component_eq_iff_nonempty_path R x y).trans ?_
  constructor
  · rintro ⟨p⟩
    obtain ⟨q, _⟩ := (CategoryTheory.Quotient.functor R).map_surjective p
    obtain ⟨w, _⟩ :=
      (CategoryTheory.Quotient.functor (@Quiver.FreeGroupoid.redStep V _)).map_surjective q
    exact ⟨w⟩
  · rintro ⟨w⟩
    exact ⟨(CategoryTheory.Quotient.functor R).map
      ((CategoryTheory.Quotient.functor (@Quiver.FreeGroupoid.redStep V _)).map w)⟩

section Representatives

variable (root : Quotient (componentSetoid R) → V)
  (member : ∀ j, Quotient.mk (componentSetoid R) (root j) = j)

include member in
/-- Choose an actual signed word as in Chapter 9.4 before (9.8), using
the empty word at the chosen representative of each class. -/
noncomputable def signedPathFromRoot (j : Quotient (componentSetoid R))
    (x : V) (hx : Quotient.mk (componentSetoid R) x = j) :
    @Quiver.Path (Quiver.Symmetrify V) _ (root j) x := by
  classical
  by_cases h : x = root j
  · subst x
    exact .nil
  · exact Classical.choice ((component_eq_iff_signed_path R (root j) x).mp
      ((member j).trans hx.symm))

/-- The path chosen at the root is empty even before imposing the path laws. -/
theorem signed_path_from_root_self (j : Quotient (componentSetoid R)) :
    signedPathFromRoot R root member j (root j) (member j) = .nil := by
  simp [signedPathFromRoot]

/-- Given a root in each component, project the actual signed words through
free reduction and the path laws for use in (9.8). -/
noncomputable def rootsOfRepresentatives : Roots R (Quotient (componentSetoid R)) where
  component := Quotient.mk (componentSetoid R)
  root := root
  root_mem := member
  edge_mem := fun e => (component_eq_iff_nonempty_path R _ _).mpr ⟨namedEdge R e⟩
  path := fun j x hx => (CategoryTheory.Quotient.functor R).map
    ((CategoryTheory.Quotient.functor (@Quiver.FreeGroupoid.redStep V _)).map
      (signedPathFromRoot R root member j x hx))
  normalized := by
    intro j
    rw [signed_path_from_root_self]
    rfl

end Representatives

/-- Choosing one representative per quotient class gives the normalized
paths for Lemma 9.11, including when the vertex type is empty. -/
noncomputable def chooseRoots : Roots R (Quotient (componentSetoid R)) :=
  rootsOfRepresentatives R Quotient.out Quotient.out_eq

variable {R} (X : Model R)

/-- Equation (9.8) for any root choices in Chapter 9.4. Transport of
the loop factors through the original edge bijection and the two chosen
paths, using the model's compatibility with the path laws. -/
theorem transport_root_loop {J : Type*} (D : Roots R J) (j : J)
    {x y : V} (e : x ⟶ y) (hx : D.component x = j) :
    X.transport (rootLoop D j e hx) =
      (X.transport (D.path j x hx)).trans
        ((X.edge e).trans (X.transport (D.path j y ((D.edge_mem e).symm.trans hx))).symm) := by
  change X.transport (D.path j x hx ≫ namedEdge R e ≫
    Groupoid.inv (D.path j y ((D.edge_mem e).symm.trans hx))) = _
  rw [X.transport_comp, X.transport_comp, X.transport_namedEdge, X.transport_inv]

/-- Lemma 9.11 with the normalized roots constructed from the laws. For
each component of the given model, the explicit permutations (9.8)
generate holonomy without a separate root-system hypothesis. -/
theorem holonomy_generated_at_chosen_roots (j : Quotient (componentSetoid R)) :
    let D := chooseRoots R
    holonomy X (D.root j) = Subgroup.closure
      {b | ∃ (x y : V) (e : x ⟶ y) (hx : D.component x = j),
        (X.transport (D.path j x hx)).trans
          ((X.edge e).trans (X.transport (D.path j y ((D.edge_mem e).symm.trans hx))).symm) = b} := by
  simpa only [transport_root_loop] using holonomy_generated X (chooseRoots R) j

end SHIGURE.Holonomy
