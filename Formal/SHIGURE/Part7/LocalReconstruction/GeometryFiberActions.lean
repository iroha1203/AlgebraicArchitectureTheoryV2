import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRealizationMaps

/-! # Transport of arbitrary realization maps (Example 22.2b)

## Implementation notes

Two contexts determine three function spaces even when the context category
has no arrow between them. An explicit comparison acts on every such triple
by conjugation. Naturality on the category is the additional statement that
this action agrees with the designated arrows. The action has two composition
laws, one for triples inside a realization and one for successive comparisons.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- A map of actual carriers, with the observable component pointing backwards. -/
@[ext]
structure FiberArrow {C : Type u} (U : RealTypes C) (i j : C) where
  /-- Forward map of supports. -/
  support : U.Support i → U.Support j
  /-- Forward map of axes. -/
  axis : U.Axis i → U.Axis j
  /-- Restriction of observables. -/
  observable : U.Observable j → U.Observable i

variable {A B C D J : Type u} {U : RealTypes C} {V : RealTypes D} {W : RealTypes J}
  {E : C → C → Type u} {F : D → D → Type u} {i j k : C}

namespace FiberArrow

/-- The three identity functions. -/
def identity (U : RealTypes C) (i : C) : FiberArrow U i i := ⟨id, id, id⟩

/-- The two forward functions and the two restrictions compose in opposite orders. -/
def comp (g : FiberArrow U i j) (h : FiberArrow U j k) : FiberArrow U i k :=
  ⟨h.support ∘ g.support, h.axis ∘ g.axis, g.observable ∘ h.observable⟩

/-- The triple designated by an actual context arrow. -/
def ofEdge (r : Realization A E U) (g : E i j) : FiberArrow U i j :=
  ⟨r.push g, r.axis g, r.pull g⟩

/-- The four tests for an actual restriction. The image may read only members
of the original family, even at supports that had no source reading. -/
structure Restriction (g : FiberArrow U i j) (r : Realization A E U) (member : A → Prop) :
    Prop where
  /-- Every read Atom is still readable. -/
  supports : ∀ x y, r.supports i x y → r.supports j (g.support x) y
  /-- Selected axes are preserved. -/
  axes : ∀ x, r.axes i x → r.axes j (g.axis x)
  /-- Selected observables restrict in the opposite direction. -/
  observables : ∀ x, r.observables j x → r.observables i (g.observable x)
  /-- A support image introduces no Atom outside the family. -/
  selected : ∀ x y, r.supports j (g.support x) y → member y

/-- Every designated arrow of a valid realization is a restriction. -/
theorem ofEdge_restriction {r : Realization A E U} {s : Composition E} {p : A → Prop}
    (h : r.Valid s p) (g : E i j) : (ofEdge r g).Restriction r p :=
  ⟨h.supports g, h.axes g, h.observables g, fun _ => h.selected _ _⟩

end FiberArrow

namespace RealMap

variable {f : C → D} {b : D → J} (a : RealMap .explicit f U V)

/-- Use the inverse graph at the input and the forward graph at the output. -/
def transport (g : FiberArrow U i j) : FiberArrow V (f i) (f j) where
  support y := Equiv.toFun (a.support j) (g.support (Equiv.symm (a.support i) y))
  axis y := Equiv.toFun (a.axis j) (g.axis (Equiv.symm (a.axis i) y))
  observable y := Equiv.toFun (a.observable i) (g.observable (Equiv.symm (a.observable j) y))

/-- Naturality of support transport for every triple. -/
theorem transport_support (g : FiberArrow U i j) (x : U.Support i) :
    (a.transport g).support (Equiv.toFun (a.support i) x) =
      Equiv.toFun (a.support j) (g.support x) := by
  simp only [transport, Equiv.toFun_as_coe, Equiv.symm_apply_apply]

/-- Naturality of axis transport for every triple. -/
theorem transport_axis (g : FiberArrow U i j) (x : U.Axis i) :
    (a.transport g).axis (Equiv.toFun (a.axis i) x) =
      Equiv.toFun (a.axis j) (g.axis x) := by
  simp only [transport, Equiv.toFun_as_coe, Equiv.symm_apply_apply]

/-- Naturality of observable transport starts in the second context. -/
theorem transport_observable (g : FiberArrow U i j) (x : U.Observable j) :
    (a.transport g).observable (Equiv.toFun (a.observable j) x) =
      Equiv.toFun (a.observable i) (g.observable x) := by
  simp only [transport, Equiv.toFun_as_coe, Equiv.symm_apply_apply]

/-- Pointwise naturality forces the entire target triple. -/
theorem transport_unique (g : FiberArrow U i j) (h : FiberArrow V (f i) (f j))
    (hs : ∀ x, h.support (Equiv.toFun (a.support i) x) = Equiv.toFun (a.support j) (g.support x))
    (ha : ∀ x, h.axis (Equiv.toFun (a.axis i) x) = Equiv.toFun (a.axis j) (g.axis x))
    (ho : ∀ x, h.observable (Equiv.toFun (a.observable j) x) =
      Equiv.toFun (a.observable i) (g.observable x)) : h = a.transport g := by
  apply FiberArrow.ext
  · funext y
    obtain ⟨x, rfl⟩ := Equiv.surjective (a.support i) y
    exact (hs x).trans (a.transport_support g x).symm
  · funext y
    obtain ⟨x, rfl⟩ := Equiv.surjective (a.axis i) y
    exact (ha x).trans (a.transport_axis g x).symm
  · funext y
    obtain ⟨x, rfl⟩ := Equiv.surjective (a.observable j) y
    exact (ho x).trans (a.transport_observable g x).symm

/-- The identity comparison fixes the full space of triples. -/
theorem identity_transport (g : FiberArrow U i j) :
    (identity .explicit U).transport g = g := rfl

/-- Transport along consecutive comparisons, including the two inverse legs. -/
theorem comp_transport (c : RealMap .explicit b V W) (g : FiberArrow U i j) :
    (a.comp c).transport g = c.transport (a.transport g) := rfl

/-- Transport takes identity triples to identity triples. -/
theorem transport_identity (i : C) :
    a.transport (FiberArrow.identity U i) = FiberArrow.identity V (f i) :=
  (a.transport_unique _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).symm

/-- Arbitrary triples compose after transport, including the reversed observable. -/
theorem transport_comp (g : FiberArrow U i j) (h : FiberArrow U j k) :
    a.transport (g.comp h) = (a.transport g).comp (a.transport h) := by
  symm
  apply a.transport_unique
  all_goals
    intro x
    simp only [FiberArrow.comp, Function.comp_apply, transport_support, transport_axis,
      transport_observable]

/-- On a designated arrow the extra action is the one supplied by the context functor. -/
theorem Preserves.transport_edge {p : OnArrows E F} {a : RealMap .explicit p.obj U V}
    {r : Realization A E U} {s : Realization B F V} {atom : A → B}
    (h : Preserves (f := p) a r s atom) (g : E i j) :
    a.transport (.ofEdge r g) = .ofEdge s (p.map g) :=
  (a.transport_unique _ _ (fun x => (h.push g x).symm) (fun x => (h.axes g x).symm)
    (fun x => (h.pull g x).symm)).symm

end RealMap

end SHIGURE.Reconstruction.Geometry
