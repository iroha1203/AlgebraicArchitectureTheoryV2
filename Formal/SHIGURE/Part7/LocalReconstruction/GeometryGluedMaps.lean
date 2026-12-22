import Formal.SHIGURE.Part7.LocalReconstruction.GeometryChartMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryGluing

/-! # Comparison of glued chart presentations (Example 22.2b)

## Implementation notes

Naturality on the actual arrows from an overlap to the two pieces gives
a homomorphism of matching-family rings. The same component formula gives
its identity and composition laws. Where a root represents glued sections,
the restriction maps conjugate this homomorphism to the original comparison
on the root. The same squares define a natural transformation of chart
presheaves along the reconstructed context functor.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry.RawMap.Preserves

open CategoryTheory Opposite

variable {m : Mode} {L C D H : Type u} {E : C → C → Type u} {F : D → D → Type u}
  {G : H → H → Type u} {f : OnArrows E F} {g : OnArrows F G}
  {N : C → Names L} {M : D → Names L} {K : H → Names L}
  {R S T : Type v} [CommRing R] [CommRing S] [CommRing T]
  {a : RawMap m f N M R S} {b : RawMap m g M K S T}
  {p : Raw E N R} {q : Raw F M S} {r : Raw G K T}
  {s : Composition E} {t : Composition F} {u : Composition G}
  (h : a.Preserves p q) (hp : p.Valid s) (hq : q.Valid t) (d : Cover E)

/-- Pairwise agreement is preserved on the entire transported cover. -/
theorem maps_matching (x : ∀ i, p.Sections (d.piece i)) (hx : p.Matches hp d x) :
    q.Matches hq (d.map f) (fun i => h.quotient (d.piece i) (x i)) := by
  intro i j
  exact (h.natural hp hq (d.left i j) (x i)).symm.trans
    ((congrArg (h.quotient (d.pair i j)) (hx i j)).trans
      (h.natural hp hq (d.right i j) (x j)))

/-- Comparison of the equalizer rings built from the original primitive restrictions. -/
def glued : p.glued hp d →+* q.glued hq (d.map f) where
  toFun x := ⟨_, h.maps_matching hp hq d x.val x.property⟩
  map_zero' := Subtype.ext (funext fun i => map_zero (h.quotient (d.piece i)))
  map_one' := Subtype.ext (funext fun i => map_one (h.quotient (d.piece i)))
  map_add' x y := Subtype.ext
    (funext fun i => map_add (h.quotient (d.piece i)) (x.val i) (y.val i))
  map_mul' x y := Subtype.ext
    (funext fun i => map_mul (h.quotient (d.piece i)) (x.val i) (y.val i))

/-- The component at a piece is precisely the earlier comparison of chart rings. -/
theorem glued_value (x : p.glued hp d) (i : d.Index) :
    (h.glued hp hq d x).val i = h.quotient (d.piece i) (x.val i) := rfl

/-- Both paths from a root section give exactly the same glued section. -/
theorem root (hf : f.Preserves s t) (hd : d.Valid s) (x : p.Sections d.root) :
    h.glued hp hq d (p.toGlued hp d hd x) =
      q.toGlued hq (d.map f) (hd.map hf) (h.quotient d.root x) :=
  Subtype.ext (funext fun i => h.natural hp hq (d.inclusion i) x)

/-- On the gluing presentation the two ring isomorphisms conjugate the recovered maps. -/
theorem glueIso_natural (hf : f.Preserves s t) (hd : d.Valid s) (ep : p.Extends hp d)
    (eq : q.Extends hq (d.map f)) (x : p.Sections d.root) :
    h.glued hp hq d (p.glueIso hp d hd ep x) =
      q.glueIso hq (d.map f) (hd.map hf) eq (h.quotient d.root x) :=
  h.root hp hq d hf hd x

/-- The identity acts by the identity on the matching-family ring. -/
theorem glued_id (m : Mode) :
    (preserves_id m p).glued hp hp d = RingHom.id _ := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  funext i
  exact RingHom.congr_fun (quotient_id m p (d.piece i)) (x.val i)

/-- The composite uses the very same variable and coefficient maps on every piece. -/
theorem glued_comp (k : b.Preserves q r) (hr : r.Valid u) :
    (h.comp k).glued hp hr d = (k.glued hq hr (d.map f)).comp (h.glued hp hq d) := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  funext i
  exact RingHom.congr_fun (h.quotient_comp k (d.piece i)) (x.val i)

/-- The same naturality proof defines the actual comparison of chart presheaves. -/
def transformation (hs : s.Valid) (ht : t.Valid) (hf : f.Preserves s t) :
    letI := s.category hs
    letI := t.category ht
    p.presheaf hp hs ⟶ (f.functor hf hs ht).op ⋙ q.presheaf hq ht := by
  letI := s.category hs
  letI := t.category ht
  exact
    { app := fun i => ↾(h.quotient i.unop)
      naturality := fun _ _ a => by
        ext x : 1
        exact h.natural hp hq a.unop x }

/-- On any site on which the two diagrams satisfy the matching test, the recovered
quotient maps have exactly one finite sheaf graph, including all negative answers. -/
theorem sheaf_entries (hs : s.Valid) (ht : t.Valid) (hf : f.Preserves s t) :
    letI := s.category hs
    letI := t.category ht
    ∀ (J : GrothendieckTopology C) (e : SheafTables.Matching J (p.presheaf hp hs))
      (e' : SheafTables.Matching J ((f.functor hf hs ht).op ⋙ q.presheaf hq ht)),
      let X : Sheaf J (Type (max u v)) :=
        ⟨p.presheaf hp hs, (SheafTables.matching_iff _ _).mp e⟩
      let Y : Sheaf J (Type (max u v)) :=
        ⟨(f.functor hf hs ht).op ⋙ q.presheaf hq ht, (SheafTables.matching_iff _ _).mp e'⟩
      ∃! z : SheafGraph X Y, ∀ i x y, z.val.graph i x y ↔ h.quotient i.unop x = y := by
  letI := s.category hs
  letI := t.category ht
  intro J e e'
  let X : Sheaf J (Type (max u v)) :=
    ⟨p.presheaf hp hs, (SheafTables.matching_iff _ _).mp e⟩
  let Y : Sheaf J (Type (max u v)) :=
    ⟨(f.functor hf hs ht).op ⋙ q.presheaf hq ht, (SheafTables.matching_iff _ _).mp e'⟩
  let k : X ⟶ Y := ⟨h.transformation hp hq hs ht hf⟩
  refine ⟨SheafGraph.read k, ?_, ?_⟩
  · intro i x y
    rw [SheafGraph.mem_iff, SheafGraph.value_read]
    rfl
  · intro z hz
    apply SheafGraph.ext
    intro i x
    rw [SheafGraph.value_read]
    exact (SheafGraph.mem_iff z i x _).mp ((hz i x _).mpr rfl)

end SHIGURE.Reconstruction.Geometry.RawMap.Preserves
