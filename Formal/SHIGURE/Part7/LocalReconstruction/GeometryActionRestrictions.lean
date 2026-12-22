import Formal.SHIGURE.Part7.LocalReconstruction.GeometryFiberActions
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryReadingReflection

/-! # Restrictions under explicit realization comparisons (Example 22.2b)

## Implementation notes

The tests apply to every triple of fiber maps, including triples outside
the designated context action. Transport uses the inverse readings at the
input of each component. Reflection tests just the forward images, so even
the Atom map can be arbitrary in that direction. The family condition in
each direction follows from validity at the receiving support, including
supports with no reading before the map.
-/

universe u

namespace SHIGURE.Reconstruction.Geometry

variable {A B C D : Type u} {U : RealTypes C} {V : RealTypes D}
  {E : C → C → Type u} {F : D → D → Type u} {i j l : C}
  {r : Realization A E U} {s : Realization B F V} {m : A → Prop} {n : B → Prop}

namespace FiberArrow.Restriction

/-- For the identity in Example 22.2b, the local family condition from
`Realization.Valid.selected` suffices at the single context in question. -/
theorem identity (i : C) (h : ∀ x y, r.supports i x y → m y) :
    (FiberArrow.identity U i).Restriction r m :=
  ⟨fun _ _ => id, fun _ => id, fun _ => id, h⟩

/-- The restriction tests of Example 22.2b compose. The second restriction
supplies the family condition, and the first acts last on observables. -/
theorem comp {g : FiberArrow U i j} {f : FiberArrow U j l}
    (hg : g.Restriction r m) (hf : f.Restriction r m) : (g.comp f).Restriction r m :=
  ⟨fun x y hx => hf.supports _ y (hg.supports x y hx),
    fun x hx => hf.axes _ (hg.axes x hx),
    fun x hx => hg.observables _ (hf.observables x hx),
    fun x => hf.selected (g.support x)⟩

end FiberArrow.Restriction

namespace RealMap.Exact

variable {p : OnArrows E F} {a : RealMap .explicit p.obj U V} {u : A ≃ B}
  {c : Composition E} {d : Composition F}

/-- The inverse graphs of Example 22.2b recover all inputs of the transported
restriction. Only target validity is needed to check the resulting Atom family. -/
theorem transport_restriction (h : Exact (f := p) a r s u)
    (k : Preserves (f := p) a r s u) (hs : s.Valid d n)
    {g : FiberArrow U i j} (hg : g.Restriction r m) : (a.transport g).Restriction s n := by
  refine ⟨?_, ?_, ?_, fun _ => hs.selected _ _⟩
  · intro x y hx
    rw [← u.apply_symm_apply y]
    exact k.support j _ _ (hg.supports _ _ ((h.support_symm_iff k i x y).mp hx))
  · intro x hx
    exact k.axis j _ (hg.axes _ ((h.axis_symm_iff k i x).mp hx))
  · intro x hx
    exact k.observable i _ (hg.observables _ ((h.observable_symm_iff k j x).mp hx))

/-- Reflection of restrictions in Example 22.2b uses naturality of the three
transported maps on forward images and the source family condition. -/
theorem restriction_of_transport {atom : A → B} (h : Exact (f := p) a r s atom)
    (k : Preserves (f := p) a r s atom) (hr : r.Valid c m)
    {g : FiberArrow U i j} (hg : (a.transport g).Restriction s n) : g.Restriction r m := by
  refine ⟨?_, ?_, ?_, fun _ => hr.selected _ _⟩
  · intro x y hx
    apply (h.support_iff k j (g.support x) y).mpr
    rw [← a.transport_support]
    exact hg.supports _ _ ((h.support_iff k i x y).mp hx)
  · intro x hx
    apply (h.axis_iff k j (g.axis x)).mpr
    rw [← a.transport_axis]
    exact hg.axes _ ((h.axis_iff k i x).mp hx)
  · intro x hx
    apply (h.observable_iff k i (g.observable x)).mpr
    rw [← a.transport_observable]
    exact hg.observables _ ((h.observable_iff k j x).mp hx)

/-- In Example 22.2b the explicit comparison of valid realizations preserves
and reflects restrictions along the given Atom and fiber bijections. -/
theorem transport_restriction_iff (h : Exact (f := p) a r s u)
    (k : Preserves (f := p) a r s u) (hr : r.Valid c m) (hs : s.Valid d n)
    (g : FiberArrow U i j) : (a.transport g).Restriction s n ↔ g.Restriction r m :=
  ⟨h.restriction_of_transport k hr, h.transport_restriction k hs⟩

end RealMap.Exact

end SHIGURE.Reconstruction.Geometry
