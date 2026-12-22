import Formal.SHIGURE.Part7.LocalReconstruction.GeometryIntersections

/-! # Commuting squares need not give intersections (Example 22.2b)

## Implementation notes

In the order false ≤ true, two copies of the top context have the top
as their intersection. Replacing both the pair and the triple by the
bottom keeps all face equations but destroys the common-refinement test.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples.Chain

/-- A two-element order, keeping arrows in a type. -/
abbrev Arrow (x y : Bool) := PLift (x = true → y = true)

/-- Identity and transitivity for the two-element order. -/
def composition : Composition Arrow := ⟨fun _ => ⟨id⟩, fun f g => ⟨g.down ∘ f.down⟩⟩

/-- This is a category of contexts. -/
theorem lawful : composition.Valid :=
  ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
   fun _ _ _ => Subsingleton.elim _ _⟩

/-- Two copies of the whole context, with the same candidate name for all intersections. -/
def repeated (q : Bool) : Cover Arrow where
  root := true
  Index := Bool
  piece _ := true
  pair _ _ := q
  triple _ _ _ := q
  inclusion _ := ⟨id⟩
  left _ _ := ⟨fun _ => rfl⟩
  right _ _ := ⟨fun _ => rfl⟩
  first _ _ _ := ⟨id⟩
  outer _ _ _ := ⟨id⟩
  last _ _ _ := ⟨id⟩

/-- All visibility requirements hold for both choices of overlap. -/
def coverage (q : Bool) : Coverage Bool Arrow :=
  ⟨fun _ _ => True, fun _ _ => True, fun d => d = repeated q⟩

/-- In either case the named arrows form a commutative diagram with visible faces. -/
theorem faces (q : Bool) : (coverage q).Valid composition (fun _ => False) id := by
  intro d hd
  change d = repeated q at hd
  subst d
  refine ⟨?_, fun _ _ => Or.inl ⟨false, trivial⟩, fun _ _ => trivial⟩
  constructor <;> intros <;> exact Subsingleton.elim _ _

/-- The original patch test passes at the top patches. The new root
visibility test rejects a hidden face when its named context is false. -/
theorem invisible :
    ¬ Coverage.Valid { coverage false with visible := fun x _ => x = true }
      composition (fun _ => False) id := by
  intro h
  exact Bool.false_ne_true ((h (repeated false) rfl).2.2 false true)

/-- The actual binary intersection operation on this order. -/
def meet : Overlap.Rule Bool := fun x => x.2.1 && x.2.2

/-- The operation on all pairs supports every required lift for the true intersections. -/
theorem top : Overlap.Valid (coverage true) meet where
  lower b x y hx _ :=
    ⟨⟨⟨fun h => (Bool.and_eq_true _ _ |>.mp h).1⟩⟩,
      ⟨⟨fun h => (Bool.and_eq_true _ _ |>.mp h).2⟩⟩,
      ⟨⟨fun h => hx.down (Bool.and_eq_true _ _ |>.mp h).1⟩⟩⟩
  lift b x y z _ _ hx hy :=
    ⟨⟨fun h => (Bool.and_eq_true _ _).mpr ⟨hx.down h, hy.down h⟩⟩⟩
  pair p hp := by
    change p = repeated true at hp
    subst p
    exact fun _ _ => rfl
  triple p hp := by
    change p = repeated true at hp
    subst p
    exact fun _ _ _ => ⟨⟨id⟩⟩

/-- No possible choice on the other triples can repair the bottom overlap:
the common refinement true itself cannot map to false. -/
theorem bottom (m : Overlap.Rule Bool) : ¬ Overlap.Valid (coverage false) m := by
  intro h
  obtain ⟨a⟩ := h.pair_lift (p := repeated false) rfl
    (i := false) (j := true) (z := true) ⟨id⟩ ⟨id⟩
  exact Bool.false_ne_true (a.down rfl)

end SHIGURE.Reconstruction.Geometry.Examples.Chain
