import Formal.SHIGURE.Part7.ChangePathsCosts.RenamedPathObjects

/-! # The groupoid of comparisons after a primitive renaming (Proposition E.7)

## Implementation notes

Changing step names commutes with the two endpoint maps up to the given
endpoint identifications. Cancel these identifications in each square to
recover the original equation. Injectivity on state comparisons then reflects
all three tests, including the tests at repeated fixed positions. The resulting
bijection on actual path morphisms acts componentwise, so compatibility with
composition follows from the primitive composition laws alone.

The object and arrow bijections are explicit. Packaging them as a categorical
equivalence uses the groupoid instance of the §8.4 pullback, which obtains
inverses from the proof that each arrow is invertible.
-/

namespace SHIGURE.PathCostComparison

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges SHIGURE.TimedPaths

universe u v w z c ch d dh j

namespace Names

variable {X : Type u} [Groupoid.{v} X] {Y : Type w} [Groupoid.{z} Y] (N : Names X Y)
    (hc : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z), N.map (f ≫ g) = N.map f ≫ N.map g)
    {x y a b : X} {a' b' : Y}

include hc

/-- Reflection and preservation of a source square, allowing the right endpoint to move. -/
theorem source_eq_iff (p : x ⟶ y) (s : x ⟶ a) (t : y ⟶ b) (g : a ⟶ b)
    (l : N.obj a ⟶ a') (r : N.obj b ⟶ b') (h : a' ⟶ b')
    (nat : N.map g ≫ r = l ≫ h) :
    N.map p ≫ (N.map t ≫ r) = (N.map s ≫ l) ≫ h ↔ p ≫ t = s ≫ g := by
  rw [Category.assoc (N.map s), ← nat, ← Category.assoc, ← Category.assoc, cancel_mono,
    ← hc, ← hc]
  exact N.map_injective.eq_iff

/-- The target square uses cancellation at the other end. -/
theorem target_eq_iff (p : x ⟶ y) (s : a ⟶ x) (t : b ⟶ y) (g : a ⟶ b)
    (l : a' ⟶ N.obj a) (r : b' ⟶ N.obj b) (h : a' ⟶ b')
    (nat : h ≫ r = l ≫ N.map g) :
    h ≫ (r ≫ N.map t) = (l ≫ N.map s) ≫ N.map p ↔ g ≫ t = s ≫ p := by
  rw [← Category.assoc h, nat, Category.assoc, Category.assoc, cancel_epi, ← hc, ← hc]
  exact N.map_injective.eq_iff

/-- Both paths use the same external identification at a fixed position. -/
theorem fixed_eq_iff (p : x ⟶ y) (s : x ⟶ a) (t : y ⟶ a) (r : N.obj a ⟶ a') :
    N.map p ≫ (N.map t ≫ r) = N.map s ≫ r ↔ p ≫ t = s := by
  rw [← Category.assoc, cancel_mono, ← hc]
  exact N.map_injective.eq_iff

end Names

namespace Renaming

variable {C : Type c} [Category.{ch} C] {D : Type d} [Category.{dh} D]
    {E : Type u} [Groupoid.{v} E] {V : Type w} [Groupoid.{z} V]
    {F : E ⥤ ChangeGroupoid C} {H : V ⥤ ChangeGroupoid D}
    {J : Type j} {n : ℕ}

section Core

variable {pos : J → Fin (n + 1)} {a : J → C} (x y : GeneralFixedPath F n pos a)

/-- Source incidence as a state comparison. -/
def startLeg (i : Fin n) : x.fst.vertex i.castSucc ⟶ (F ⋙ source C).obj (x.fst.edge i) :=
  ⟨x.fst.sourceIso i⟩

/-- Target incidence as a state comparison. -/
def endLeg (i : Fin n) : (F ⋙ target C).obj (x.fst.edge i) ⟶ x.fst.vertex i.succ :=
  ⟨x.fst.targetIso i⟩

/-- The external incidence at an arbitrary fixed time. -/
def pinLeg (k : J) : x.fst.vertex (pos k) ⟶ Core.mk (a k) :=
  ⟨generalFixedIdentification x k⟩

/-- The original §8.4 comparison tests can be read as equations in the model groupoid. -/
theorem compatible_core (p : ComparisonRows x y) :
    Compatible x y p ↔
      (∀ i : Fin n, p.1 i.castSucc ≫ startLeg y i = startLeg x i ≫ (F ⋙ source C).map (p.2 i)) ∧
      (∀ i : Fin n, (F ⋙ target C).map (p.2 i) ≫ endLeg y i = endLeg x i ≫ p.1 i.succ) ∧
      ∀ k, p.1 (pos k) ≫ pinLeg y k = pinLeg x k := by
  constructor
  · exact fun h => ⟨fun i => Core.hom_ext (h.1 i), fun i => Core.hom_ext (h.2.1 i),
      fun k => Core.hom_ext (h.2.2 k)⟩
  · exact fun h => ⟨fun i => congrArg (Core.inclusion C).map (h.1 i),
      fun i => congrArg (Core.inclusion C).map (h.2.1 i),
      fun k => congrArg (Core.inclusion C).map (h.2.2 k)⟩

end Core

variable (R : Renaming F H)
    (hs : ∀ {x y z : ModelGroupoid C} (f : x ⟶ y) (g : y ⟶ z),
      R.states.map (f ≫ g) = R.states.map f ≫ R.states.map g)
    (hl : ∀ {e f : E} (g : e ⟶ f), R.states.map ((F ⋙ source C).map g) ≫ R.src f =
      R.src e ≫ (H ⋙ source D).map (R.steps.map g))
    (ht : ∀ {e f : E} (g : e ⟶ f), (H ⋙ target D).map (R.steps.map g) ≫ R.tgt f =
      R.tgt e ≫ R.states.map ((F ⋙ target C).map g))
    (pos : J → Fin (n + 1)) (a : J → C) (b : J → D)
    (δ : ∀ k, R.states.obj ⟨a k⟩ ⟶ Core.mk (b k))

include hs hl ht in
/-- Each candidate passes precisely when its componentwise renaming passes. -/
theorem compatible_iff (x y : GeneralFixedPath F n pos a) (p : ComparisonRows x y) :
    Compatible x y p ↔ Compatible (R.paths pos a b δ x) (R.paths pos a b δ y)
      (R.comparisonRows pos a b δ x y p) := by
  rw [compatible_core, compatible_core]
  refine and_congr (forall_congr' fun i => ?_) (and_congr
    (forall_congr' fun i => ?_) (forall_congr' fun k => ?_))
  · exact (R.states.source_eq_iff hs (p.1 i.castSucc) (startLeg x i) (startLeg y i)
      ((F ⋙ source C).map (p.2 i)) (R.src _) (R.src _) _ (hl (p.2 i))).symm
  · exact (R.states.target_eq_iff hs (p.1 i.succ) (endLeg x i) (endLeg y i)
      ((F ⋙ target C).map (p.2 i)) (R.tgt _) (R.tgt _) _ (ht (p.2 i))).symm
  · exact (R.states.fixed_eq_iff hs (p.1 (pos k)) (pinLeg x k) (pinLeg y k) (δ k)).symm

/-- The primitive bijections construct bijections on both paths and all their arrows. -/
def pathNames : Names (GeneralFixedPath F n pos a) (GeneralFixedPath H n pos b) where
  obj := R.paths pos a b δ
  arrows x y := (homEquiv x y).symm.trans
    ((Equiv.subtypeEquiv (R.comparisonRows pos a b δ x y)
      (R.compatible_iff hs hl ht pos a b δ x y)).trans (homEquiv _ _))

variable {x y z : GeneralFixedPath F n pos a}

/-- The comparison at each vertex is precisely the given state comparison name. -/
theorem pathNames_vertex (f : x ⟶ y) (i : Fin (n + 1)) :
    ((R.pathNames hs hl ht pos a b δ).map f).fst.vertex i =
      R.states.map (f.fst.vertex i) := rfl

/-- The comparison at each step retains the entire witnessed comparison. -/
theorem pathNames_edge (f : x ⟶ y) (i : Fin n) :
    ((R.pathNames hs hl ht pos a b δ).map f).fst.edge i =
      R.steps.map (f.fst.edge i) := rfl

variable (hr : ∀ {e f g : E} (u : e ⟶ f) (v : f ⟶ g),
    R.steps.map (u ≫ v) = R.steps.map u ≫ R.steps.map v)

include hr in
/-- Componentwise composition on the two primitive groupoids gives composition on paths. -/
theorem pathNames_comp (f : x ⟶ y) (g : y ⟶ z) :
    (R.pathNames hs hl ht pos a b δ).map (f ≫ g) =
      (R.pathNames hs hl ht pos a b δ).map f ≫ (R.pathNames hs hl ht pos a b δ).map g :=
  TimedPaths.hom_ext (fun i => hs (f.fst.vertex i) (g.fst.vertex i))
    (fun i => hr (f.fst.edge i) (g.fst.edge i))

/-- Proposition E.7, the comparison of all fixed paths constructed from primitive names. -/
noncomputable def pathEquivalence : GeneralFixedPath F n pos a ≌ GeneralFixedPath H n pos b :=
  (R.pathNames hs hl ht pos a b δ).equivalence (R.pathNames_comp hs hl ht pos a b δ hr)

end Renaming

end SHIGURE.PathCostComparison
