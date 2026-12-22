import Formal.SHIGURE.Part7.LocalReconstruction.GeometryChartMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRestrictions

/-! # Comparing solution tuples across raw presentations

## Implementation notes

The coefficient and variable components are independent entries of a raw
comparison in Example 22.2b. For every target solution their composites
give the source solution before taking any quotient. The induced ring map
of the recovered chart computes the same assignment. This comparison is
natural for every arrow of the specified context, in both raw modes.
-/

noncomputable section

universe u v w

namespace SHIGURE.Reconstruction.Geometry.RawMap

variable {m : Mode} {L C D H : Type u} {E : C → C → Type u} {F : D → D → Type u}
  {G : H → H → Type u} {f : OnArrows E F} {g : OnArrows F G}
  {N : C → Names L} {M : D → Names L} {K : H → Names L}
  {R S T : Type v} [CommRing R] [CommRing S] [CommRing T]
  {A : Type w} [CommRing A]
  {a : RawMap m f N M R S} {b : RawMap m g M K S T}
  {p : Raw E N R} {q : Raw F M S} {r : Raw G K T}

namespace Preserves

variable (h : a.Preserves p q)

/-- Compose the target coefficient test with the prescribed ring map
and use the corresponding target variable for each source variable. -/
def pullPoint (h : a.Preserves p q) (i : C) (z : Chart.Point (q.relation (f.obj i)) A) :
    Chart.Point (p.relation i) A :=
  ⟨(z.val.1.comp a.coefficient, z.val.2 ∘ (a.atChart i).variableMap), by
    intro k
    have e := a.evaluation i (z.val.1.comp a.coefficient) z.val.1 (RingHom.id A)
      (z.val.2 ∘ (a.atChart i).variableMap) z.val.2 (fun _ => rfl) (fun _ => rfl)
      (p.relation i k)
    rw [h.relations] at e
    exact e.trans (z.property _)⟩

/-- Pulling back an actual solution gives exactly precomposition by the
recovered homomorphism of quotient rings. -/
theorem evaluate_pullPoint (i : C) (z : Chart.Point (q.relation (f.obj i)) A) :
    Chart.evaluate _ (h.pullPoint i z) = (Chart.evaluate _ z).comp (h.quotient i) := by
  apply Chart.hom_ext
  intro x
  rw [RingHom.comp_apply, h.quotient_project, Chart.evaluate_project, Chart.evaluate_project]
  exact a.evaluation i (z.val.1.comp a.coefficient) z.val.1 (RingHom.id A)
    (z.val.2 ∘ (a.atChart i).variableMap) z.val.2 (fun _ => rfl) (fun _ => rfl) x

/-- Both routes use the actual variable images of the arrow, even when
there are parallel context arrows or the coefficient map is noninjective. -/
theorem pullPoint_natural {s : Composition E} {t : Composition F}
    (hp : p.Valid s) (hq : q.Valid t) {i j} (u : E i j)
    (z : Chart.Point (q.relation (f.obj i)) A) :
    p.sendPoint hp u (h.pullPoint i z) =
      h.pullPoint j (q.sendPoint hq (f.map u) z) := by
  apply (Chart.pointEquiv _ A).injective
  change Chart.evaluate _ _ = Chart.evaluate _ _
  rw [Raw.evaluate_sendPoint, evaluate_pullPoint, evaluate_pullPoint, Raw.evaluate_sendPoint]
  exact RingHom.ext fun x => congrArg (Chart.evaluate _ z) (h.natural hp hq u x)

/-- Every tuple pulled back by a composite agrees with the two successive pullbacks. -/
theorem pullPoint_comp (k : b.Preserves q r) (i : C)
    (z : Chart.Point (r.relation (g.obj (f.obj i))) A) :
    (h.comp k).pullPoint i z = h.pullPoint i (k.pullPoint (f.obj i) z) := by
  apply (Chart.pointEquiv _ A).injective
  change Chart.evaluate _ _ = Chart.evaluate _ _
  rw [evaluate_pullPoint, evaluate_pullPoint, evaluate_pullPoint, h.quotient_comp k]
  rfl

end Preserves

/-- The identity comparison leaves the coefficient map and every value unchanged. -/
theorem pullPoint_id (m : Mode) (p : Raw E N R) (i : C) (z : Chart.Point (p.relation i) A) :
    (preserves_id m p).pullPoint i z = z := by
  apply (Chart.pointEquiv _ A).injective
  change Chart.evaluate _ _ = Chart.evaluate _ _
  rw [Preserves.evaluate_pullPoint, quotient_id]
  rfl

end SHIGURE.Reconstruction.Geometry.RawMap
