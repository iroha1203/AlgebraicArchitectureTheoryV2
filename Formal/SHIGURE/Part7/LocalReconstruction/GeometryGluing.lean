import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCharts
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCoverage
import Formal.SHIGURE.Part7.LocalReconstruction.SheafCarriers

/-! # Gluing the recovered charts (Example 22.2b)

## Implementation notes

The agreement equations use the very same ring maps constructed from the
variable images. Matching families form a subring, so gluing along the
specified overlaps is computed even when a separate ring at the root
is absent from a presentation. If the root is required to represent the
matching families, the unique extension test gives a ring isomorphism.
The sheaf condition on any supplied site is the matching-family test of
Theorem 22.2a, applied to the recovered diagram.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry.Raw

open CategoryTheory Opposite

variable {L C : Type u} {E : C → C → Type u} {N : C → Names L}
  {R : Type v} [CommRing R] {s : Composition E}
  (p : Raw E N R) (h : p.Valid s) (d : Cover E)

/-- Each pair of restrictions makes sense at the independently named overlap. -/
def Matches (h : p.Valid s) (d : Cover E)
    (x : ∀ i, p.Sections (d.piece i)) : Prop :=
  ∀ i j, p.restrict h (d.left i j) (x i) = p.restrict h (d.right i j) (x j)

/-- The two restrictions from any root section give the same overlap value. -/
theorem pair (hd : d.Valid s) (x : p.Sections d.root) :
    p.Matches h d (fun i => p.restrict h (d.inclusion i) x) := by
  intro i j
  rw [← restrict_mul, ← restrict_mul, hd.pair]

/-- All three pairs of composites down to a triple overlap agree. -/
theorem triple (hd : d.Valid s) (i j k : d.Index) :
    (∀ x, p.restrict h (d.first i j k) (p.restrict h (d.left i j) x) =
      p.restrict h (d.outer i j k) (p.restrict h (d.left i k) x)) ∧
    (∀ x, p.restrict h (d.first i j k) (p.restrict h (d.right i j) x) =
      p.restrict h (d.last i j k) (p.restrict h (d.left j k) x)) ∧
    (∀ x, p.restrict h (d.outer i j k) (p.restrict h (d.right i k) x) =
      p.restrict h (d.last i j k) (p.restrict h (d.right j k) x)) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [← restrict_mul, ← restrict_mul, hd.first]
  · rw [← restrict_mul, ← restrict_mul, hd.middle]
  · rw [← restrict_mul, ← restrict_mul, hd.last]

/-- The actual equalizer ring of the specified overlap restrictions. -/
def glued (h : p.Valid s) (d : Cover E) : Subring (∀ i, p.Sections (d.piece i)) where
  carrier := {x | p.Matches h d x}
  zero_mem' := fun i j => by simp
  one_mem' := fun i j => by simp
  add_mem' := by
    intro x y hx hy i j
    simp only [Pi.add_apply, map_add, hx i j, hy i j]
  neg_mem' := by
    intro x hx i j
    simp only [Pi.neg_apply, map_neg, hx i j]
  mul_mem' := by
    intro x y hx hy i j
    simp only [Pi.mul_apply, map_mul, hx i j, hy i j]

/-- Canonical map to the matching-family ring, without any existence assumption. -/
def toGlued (hd : d.Valid s) : p.Sections d.root →+* p.glued h d where
  toFun x := ⟨_, p.pair h d hd x⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' x y := Subtype.ext (funext fun _ => map_add _ x y)
  map_mul' x y := Subtype.ext (funext fun _ => map_mul _ x y)

/-- The root extension condition, expressed only using the restriction maps. -/
def Extends (h : p.Valid s) (d : Cover E) : Prop :=
  ∀ x, p.Matches h d x → ∃! y, ∀ i, p.restrict h (d.inclusion i) y = x i

/-- Exact criterion for recovering the ring at the root by overlap gluing. -/
theorem extends_iff (hd : d.Valid s) :
    p.Extends h d ↔ Function.Bijective (p.toGlued h d hd) := by
  constructor
  · intro a
    constructor
    · intro x y e
      have eq := (a _ (p.pair h d hd x))
      exact eq.unique (fun _ => rfl) (fun i => congrArg (fun z => z.val i) e.symm)
    · intro z
      obtain ⟨x, hx, _⟩ := a z.val z.property
      exact ⟨x, Subtype.ext (funext hx)⟩
  · intro a x hx
    obtain ⟨y, hy⟩ := a.2 ⟨x, hx⟩
    exact ⟨y, fun i => congrArg (fun z => z.val i) hy, fun z hz =>
      a.1 ((Subtype.ext (funext hz)).trans hy.symm)⟩

/-- The two constructions of sections are isomorphic as rings on a gluing presentation. -/
def glueIso (hd : d.Valid s) (a : p.Extends h d) : p.Sections d.root ≃+* p.glued h d :=
  RingEquiv.ofBijective _ ((p.extends_iff h d hd).mp a)

/-- The recovered ring restrictions give the chart diagram on every context. -/
def presheaf (h : p.Valid s) (hs : s.Valid) :
    letI := s.category hs
    Cᵒᵖ ⥤ Type (max u v) := by
  letI := s.category hs
  exact
    { obj := fun i => p.Sections i.unop
      map := fun f => ↾(p.restrict h f.unop)
      map_id := fun i => by ext x : 1; exact p.restrict_unit h i.unop x
      map_comp := fun f g => by ext x : 1; exact p.restrict_mul h g.unop f.unop x }

/-- Reconstruct the sheaf presentation by finite queries on these very same maps.
The matching-family test is imposed before constructing the sheaf. -/
theorem recover_sheaf (hs : s.Valid) :
    letI := s.category hs
    ∀ J : GrothendieckTopology C, SheafTables.Matching J (p.presheaf h hs) ↔
      ∃ t : SheafTables.Carrier.{max u v} J,
        (SheafTables.Carrier.assemble t).val = p.presheaf h hs := by
  letI := s.category hs
  intro J
  constructor
  · intro a
    let t : SheafTables.Carrier.{max u v} J :=
      ⟨_, SheafTables.Transport.read (p.presheaf h hs), by
        rw [SheafTables.Transport.presheaf_read]
        exact a⟩
    exact ⟨t, SheafTables.Transport.presheaf_read _⟩
  · rintro ⟨t, ht⟩
    rw [← ht]
    exact (SheafTables.matching_iff _ _).mpr (SheafTables.Carrier.assemble t).cond

end SHIGURE.Reconstruction.Geometry.Raw
