import Formal.SHIGURE.Part7.LocalReconstruction.GeometryReturnCharts
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryGluing

/-! # Gluing a signed comparison over a target cover (Example 22.2b)

## Implementation notes

Read the source sections over the image of the target diagram under
the return functor. This keeps all target patches and their prescribed
overlap arrows, even when the forward context map misses some names.
The root square holds on all valid diagrams. Its version with the two
gluing isomorphisms uses exactly the two unique extension tests.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry.ReturnChart

open CategoryTheory Opposite

variable {m : Mode} {L C D H : Type u} {E : C → C → Type u} {F : D → D → Type u}
  {G : H → H → Type u} {g : OnArrows F E} {k : OnArrows G F}
  {N : C → Names L} {M : D → Names L} {K : H → Names L}
  {R S T : Type v} [CommRing R] [CommRing S] [CommRing T]
  {a : ReturnChart m g N M R S} {b : ReturnChart m k M K S T}
  {p : Raw E N R} {q : Raw F M S} {r : Raw G K T}
  {s : Composition E} {t : Composition F} {u : Composition G}
  (h : a.Preserves (p.reindex g) q) (hp : p.Valid s) (hq : q.Valid t) (d : Cover F)

/-- The piecewise images agree on the very same target overlaps. -/
theorem maps_matching (x : ∀ i, p.Sections (g.obj (d.piece i))) (hx : p.Matches hp (d.map g) x) :
    q.Matches hq d (fun i => h.quotient (d.piece i) (x i)) := by
  intro i j
  exact (natural h hp hq (d.left i j) (x i)).symm.trans
    ((congrArg (h.quotient (d.pair i j)) (hx i j)).trans
      (natural h hp hq (d.right i j) (x j)))

/-- A ring homomorphism on the actual matching-family subrings. -/
def glued : p.glued hp (d.map g) →+* q.glued hq d where
  toFun x := ⟨_, maps_matching h hp hq d x.val x.property⟩
  map_zero' := Subtype.ext (funext fun i => map_zero (h.quotient (d.piece i)))
  map_one' := Subtype.ext (funext fun i => map_one (h.quotient (d.piece i)))
  map_add' x y := Subtype.ext
    (funext fun i => map_add (h.quotient (d.piece i)) (x.val i) (y.val i))
  map_mul' x y := Subtype.ext
    (funext fun i => map_mul (h.quotient (d.piece i)) (x.val i) (y.val i))

/-- Reading any patch after gluing computes precisely the quotient substitution. -/
theorem glued_value (x : p.glued hp (d.map g)) (i : d.Index) :
    (glued h hp hq d x).val i = h.quotient (d.piece i) (x.val i) := rfl

/-- Comparison with the target root uses the backward action on each inclusion. -/
theorem root (hg : g.Preserves t s) (hd : d.Valid t) (x : p.Sections (g.obj d.root)) :
    glued h hp hq d (p.toGlued hp (d.map g) (hd.map hg) x) =
      q.toGlued hq d hd (h.quotient d.root x) :=
  Subtype.ext (funext fun i => natural h hp hq (d.inclusion i) x)

/-- With unique extension at the two given covers, the comparison is conjugate
to the map of quotient rings at the roots. -/
theorem glueIso_natural (hg : g.Preserves t s) (hd : d.Valid t)
    (ep : p.Extends hp (d.map g)) (eq : q.Extends hq d) (x : p.Sections (g.obj d.root)) :
    glued h hp hq d (p.glueIso hp (d.map g) (hd.map hg) ep x) =
      q.glueIso hq d hd eq (h.quotient d.root x) :=
  root h hp hq d hg hd x

/-- Each reconstructed diagonal acts by the identity on the matching families. -/
theorem glued_id (m : Mode) :
    glued (g := OnArrows.identity F) (p := q) (RawMap.preserves_id m q) hq hq d =
      RingHom.id _ := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  funext i
  exact RingHom.congr_fun (RawMap.quotient_id m q (d.piece i)) (x.val i)

/-- A composite uses as its intermediate cover exactly the image under the
second return graph. -/
theorem glued_comp (l : b.Preserves (q.reindex k) r) (hr : r.Valid u) (c : Cover G) :
    glued (preserves_comp h l) hp hr c =
      (glued l hq hr c).comp (glued h hp hq (c.map k)) := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  funext i
  exact RingHom.congr_fun (quotient_comp h l (c.piece i)) (x.val i)

/-- The comparison of presheaves is defined on the entire target category. -/
def transformation (hs : s.Valid) (ht : t.Valid) (hg : g.Preserves t s) :
    letI := s.category hs
    letI := t.category ht
    (g.functor hg ht hs).op ⋙ p.presheaf hp hs ⟶ q.presheaf hq ht := by
  letI := s.category hs
  letI := t.category ht
  exact
    { app := fun i => ↾(h.quotient i.unop)
      naturality := fun _ _ w => by
        ext x : 1
        exact natural h hp hq w.unop x }

end SHIGURE.Reconstruction.Geometry.ReturnChart
